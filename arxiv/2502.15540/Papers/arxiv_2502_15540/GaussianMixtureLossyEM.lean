module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Generalization Guarantees for Representation Learning via Data-Dependent
   Gaussian Mixture Priors", arXiv:2502.15540 (v2), https://arxiv.org/abs/2502.15540. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15540.GaussianMixtureLossy
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Lossy $D_{\mathrm{prod}}$, $D_{\mathrm{est}}$, M-Step Optimality, and Counterexamples

Formalizes `arXiv:2502.15540v2` App. C.3 (part 2) under standard Lean axioms: `lossyDProd`,
`lossyDEst`, `lossyEstSurrogate` ($\hat{\gamma} = (2\gamma + \beta)/3$ mean and
$\varepsilon$-canceling variance optimality), a sharpness separation showing `lossyDProd` need not
lower-bound KL against `lossyIndepPrior`, a counterexample to raw mean stationarity, and App. C.3
stochastic EM updates with `< -ε` variance positivity failure and clamped repair.

## Main declarations

* `Papers.arxiv_2502_15540.lossySimpProdIntegral`, `lossyDProd`, `lossyDEst`,
  `lossyDProd_le_klDiv_meanPart_le_lossyKLUpper`, `lossyDProd_gt_indepPrior_klDiv_counterexample`,
  `lossyProdResp`, `lossyTildeResp`, `lossyHatResp`, `lossyOptWeights`, `lossyOptMean`,
  `lossyEstSurrogate`, `lossyDEst_le_lossyEstSurrogate`, `lossyEstSurrogate_mStep_optimality`,
  `lossyDEst_raw_mean_stationarity_counterexample`.
* `Papers.arxiv_2502_15540.lossyClassCount_tilde_pos`,
  `Papers.arxiv_2502_15540.lossyEst_stochastic_updates_properties`,
  `Papers.arxiv_2502_15540.lossy_raw_var_update_lt_neg_eps_counterexample`.

## Source correspondence & errata

* `arXiv:2502.15540v2` App. C.3.
* Errata: `\eqref{eq:optimal_updates_lossy_single}` uniquely minimizes the EM majorizer
  `lossyEstSurrogate`, whereas raw $D_{\mathrm{est}}$ fails mean stationarity at `lossyOptMean`. In
  `\eqref{eq:updates_lossy_single_app}`, unbounded Gaussian noise yields variance `≤ 0` (even
  `< -ε`) with strictly positive probability, repaired by `clampedStochasticVarUpdateLaw`.
-/

public section

namespace Papers.arxiv_2502_15540

open Convexity MeasureTheory ProbabilityTheory InformationTheory Real TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 3. Lossy $D_{\mathrm{prod}}$, $D_{\mathrm{est}}$, M-Step Optimality, and Counterexamples -/

section LossyProdAndEM

/-- Simplified lossy Gaussian product integral $\tilde{t}_{i,m}$ for
$\hat{U}_1 \sim \mathcal{N}(\mu_x, (\sqrt{d}/2)\mathrm{I}_d)$. -/
noncomputable def lossySimpProdIntegral {d : ℕ} (μ_p μ_q : Fin d → ℝ) : ℝ :=
  exp (-∑ j : Fin d, (μ_p j - μ_q j) ^ 2 / (2 * Real.sqrt d)) / sqrt ((2 * π * Real.sqrt d) ^ d)
/-- Definitional unfolding of `lossySimpProdIntegral`. -/
theorem lossySimpProdIntegral_def {d : ℕ} (μ_p μ_q : Fin d → ℝ) : lossySimpProdIntegral μ_p μ_q =
    exp (-∑ j : Fin d, (μ_p j - μ_q j) ^ 2 / (2 * Real.sqrt d)) /
      sqrt ((2 * π * Real.sqrt d) ^ d) := by rfl
/-- Positivity of `lossySimpProdIntegral` when `0 < d`. -/
theorem lossySimpProdIntegral_pos {d : ℕ} (hd : 0 < d) (μ_p μ_q : Fin d → ℝ) :
    0 < lossySimpProdIntegral μ_p μ_q := by
  have : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  rw [lossySimpProdIntegral_def]; positivity
/-- Identification of `lossySimpProdIntegral` with `diagGaussianProductIntegral` at variance
`lossyMeanVar d` when `0 < d`. -/
theorem lossySimpProdIntegral_eq_diagGaussianProductIntegral {d : ℕ} (hd : 0 < d)
    (μ_p μ_q : Fin d → ℝ) : lossySimpProdIntegral μ_p μ_q =
      diagGaussianProductIntegral μ_p μ_q (fun _ ↦ lossyMeanVar d) (fun _ ↦ lossyMeanVar d) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  rw [diagGaussianProductIntegral_eq_exp_div_sqrt _ _ (fun _ ↦ by
      rw [lossyMeanVar_coe]; linarith only [hsd]), lossySimpProdIntegral_def]
  simp_rw [lossyMeanVar_coe, add_halves]; rw [Finset.prod_const, Finset.card_fin]

/-- Lossy product-of-Gaussians regularizer $D_{\mathrm{prod}}$ (`eq:reg_lossy_single_prod`). -/
noncomputable def lossyDProd {b C M d : ℕ} (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ)
    (α : Fin C → StdSimplex ℝ≥0 (Fin M)) (μ : Fin C → Fin M → Fin d → ℝ) : ℝ :=
  -∑ i : Fin b, ((d / 2 : ℝ) * log (π * exp 1 * Real.sqrt d) +
    log (∑ m : Fin M, ((α (y i)).weights m : ℝ) * lossySimpProdIntegral (μ_x i) (μ (y i) m)))
/-- Definitional unfolding of `lossyDProd`. -/
theorem lossyDProd_def {b C M d : ℕ} (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ)
    (α : Fin C → StdSimplex ℝ≥0 (Fin M)) (μ : Fin C → Fin M → Fin d → ℝ) :
    lossyDProd y μ_x α μ = -∑ i : Fin b, ((d / 2 : ℝ) * log (π * exp 1 * Real.sqrt d) +
      log (∑ m : Fin M, ((α (y i)).weights m : ℝ) *
        lossySimpProdIntegral (μ_x i) (μ (y i) m))) := by rfl
/-- Exact identification of `lossyDProd` with the sum of `gaussMixtureKlProdBound` on $\hat{U}_1$
against $Q_{y_i, 1}$ when `0 < d`. -/
theorem lossyDProd_eq_sum_gaussMixtureKlProdBound {b C M d : ℕ} (hd : 0 < d) (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) : lossyDProd y μ_x α μ = ∑ i : Fin b,
      gaussMixtureKlProdBound (μ_x i) (fun _ ↦ lossyMeanVar d) (α (y i)) (μ (y i))
        (fun _ _ ↦ lossyMeanVar d) := by
  rw [lossyDProd_def, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gaussMixtureKlProdBound_def]
  simp_rw [← lossySimpProdIntegral_eq_diagGaussianProductIntegral hd]
  rw [show (2 * π * exp 1) ^ d * ∏ _ : Fin d, (lossyMeanVar d : ℝ) = (π * exp 1 * Real.sqrt d) ^ d
    by rw [Finset.prod_const, Finset.card_fin, lossyMeanVar_coe, ← mul_pow]; congr 1; ring,
    log_pow]; ring

/-- Lossy average regularizer $D_{\mathrm{est}} = (D_{\mathrm{var}} + D_{\mathrm{prod}}) / 2$. -/
noncomputable def lossyDEst {b C M d : ℕ} (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ)
    (v_x : Fin b → Fin d → ℝ≥0) (γ : Fin b → StdSimplex ℝ≥0 (Fin M))
    (α : Fin C → StdSimplex ℝ≥0 (Fin M)) (μ : Fin C → Fin M → Fin d → ℝ)
    (v : Fin C → Fin M → Fin d → ℝ≥0) (ε : ℝ≥0) : ℝ :=
  (lossyDVar y μ_x v_x γ α μ v ε + lossyDProd y μ_x α μ) / 2
/-- Definitional unfolding of `lossyDEst`. -/
theorem lossyDEst_def {b C M d : ℕ} (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ)
    (v_x : Fin b → Fin d → ℝ≥0) (γ : Fin b → StdSimplex ℝ≥0 (Fin M))
    (α : Fin C → StdSimplex ℝ≥0 (Fin M)) (μ : Fin C → Fin M → Fin d → ℝ)
    (v : Fin C → Fin M → Fin d → ℝ≥0) (ε : ℝ≥0) : lossyDEst y μ_x v_x γ α μ v ε =
      (lossyDVar y μ_x v_x γ α μ v ε + lossyDProd y μ_x α μ) / 2 := by rfl

/-- Collapsed evaluation of `lossyDEst` at the E-step optimum `lossyEResp`. -/
theorem lossyDEst_lossyEResp {b C M d : ℕ} (hd : 0 < d) (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    lossyDEst y μ_x v_x (lossyEResp y μ_x v_x α μ v ε) α μ v ε =
      (lossyCollapsedVarReg y μ_x v_x α μ v ε + lossyDProd y μ_x α μ) / 2 := by
  have hsupp i m (hm : 0 < (lossyEResp y μ_x v_x α μ v ε i).weights m) :
      0 < (α (y i)).weights m := by
    obtain ⟨m₀, hm₀⟩ := (α (y i)).support_weights_nonempty
    rw [lossyEResp_def] at hm
    exact ((weights_klVariationalResp_pos_iff ⟨m₀, pos_iff_ne_zero.mpr
      (Finsupp.mem_support_iff.mp hm₀), klDiv_lossyProdLaw_ne_top hd _ _ _ _ hε⟩ m).mp hm).1
  rw [lossyDEst_def, (lossyDVar_eStep_optimality hd y μ_x v_x hsupp μ v hε).1]

/-- Lower-bound chain `lossyDProd ≤ ∑ i, klDiv(Uhat₁ || Q_{y_i,1}) ≤ ∑ i, lossyKLUpper` when
`0 < d`. -/
theorem lossyDProd_le_klDiv_meanPart_le_lossyKLUpper {b C M d : ℕ} (hd : 0 < d)
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (α : Fin C → StdSimplex ℝ≥0 (Fin M)) (μ : Fin C → Fin M → Fin d → ℝ)
    (v : Fin C → Fin M → Fin d → ℝ≥0) (ε : ℝ≥0) :
    lossyDProd y μ_x α μ ≤ ∑ i : Fin b, (klDiv (diagGaussianMeasure (μ_x i)
      (fun _ ↦ lossyMeanVar d)) (lossyMeanPrior α μ (y i))).toReal ∧
    ∑ i : Fin b, (klDiv (diagGaussianMeasure (μ_x i) (fun _ ↦ lossyMeanVar d))
      (lossyMeanPrior α μ (y i))).toReal ≤
    ∑ i : Fin b, lossyKLUpper (μ_x i) (v_x i) α μ v ε (y i) := by
  refine ⟨?_, Finset.sum_le_sum fun i _ ↦ (by
    rw [lossyKLUpper_def]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg)⟩
  rw [lossyDProd_eq_sum_gaussMixtureKlProdBound hd]; refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [lossyMeanPrior_def]
  exact (gaussMixtureKl_sandwich (μ_x i) (fun _ ↦ lossyMeanVar_ne_zero hd) (α (y i)) (μ (y i))
    (fun _ _ ↦ lossyMeanVar_ne_zero hd)).1

/-- Concrete `(b = 1, C = 1, M = 2, d = 1, ε = 1)` separation witness showing `lossyDProd` need
not lower-bound `klDiv(lossyEncoderMeasure || lossyIndepPrior)` (unlike `Uhat₁` alone). -/
theorem lossyDProd_gt_indepPrior_klDiv_counterexample :
    ∃ (y : Fin 1 → Fin 1) (μ_x : Fin 1 → Fin 1 → ℝ) (v_x : Fin 1 → Fin 1 → ℝ≥0)
      (α : Fin 1 → StdSimplex ℝ≥0 (Fin 2)) (μ : Fin 1 → Fin 2 → Fin 1 → ℝ)
      (v : Fin 1 → Fin 2 → Fin 1 → ℝ≥0),
      (∀ i j, v_x i j ≠ 0) ∧ (∀ c m j, v c m j ≠ 0) ∧ (∀ c m, 0 < (α c).weights m) ∧
      3 / 20 < lossyDProd y μ_x α μ ∧ (klDiv (lossyEncoderMeasure (μ_x 0) (v_x 0) 1)
        (lossyIndepPrior α μ v 1 (y 0))).toReal < 3 / 20 ∧
      (klDiv (lossyEncoderMeasure (μ_x 0) (v_x 0) 1)
        (lossyIndepPrior α μ v 1 (y 0))).toReal < lossyDProd y μ_x α μ := by
  let y₀ : Fin 1 → Fin 1 := fun _ ↦ 0; let μ_x₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let v_x₀ : Fin 1 → Fin 1 → ℝ≥0 := fun _ _ ↦ 1000
  let α₀ : Fin 1 → StdSimplex ℝ≥0 (Fin 2) := fun _ ↦ uniformStdSimplex (Fin 2)
  let μ₀ : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ m _ ↦ if m = 0 then 0 else 10
  let v₀ : Fin 1 → Fin 2 → Fin 1 → ℝ≥0 := fun _ _ _ ↦ 1000
  have hdprod : 3 / 20 < lossyDProd y₀ μ_x₀ α₀ μ₀ := by
    rw [lossyDProd_def, Fin.sum_univ_one, Fin.sum_univ_two, lossySimpProdIntegral_def,
      lossySimpProdIntegral_def]
    simp only [y₀, μ_x₀, α₀, μ₀, uniformStdSimplex_weights, Fintype.card_fin, Nat.cast_ofNat,
      NNReal.coe_inv, NNReal.coe_ofNat, Fin.sum_univ_one, ↓reduceIte, sub_self, zero_pow
      two_ne_zero, zero_div, neg_zero, exp_zero, Nat.cast_one, Real.sqrt_one, mul_one, pow_one,
      one_ne_zero, zero_sub, even_two, Even.neg_pow]
    rw [show (2 : ℝ)⁻¹ * (1 / sqrt (2 * π)) + 2⁻¹ * (exp (-(10 ^ 2 / 2)) / sqrt (2 * π)) =
      (2 * sqrt (2 * π))⁻¹ * (1 + exp (-50)) by norm_num; ring,
      show -((1 / 2 : ℝ) * log (π * exp 1) + log ((2 * sqrt (2 * π))⁻¹ * (1 + exp (-50)))) =
        (3 / 2 : ℝ) * log 2 - 1 / 2 - log (1 + exp (-50)) by
          rw [log_mul pi_ne_zero (exp_pos 1).ne', log_exp, log_mul (by positivity) (by positivity),
            log_inv, log_mul two_ne_zero (sqrt_pos.mpr two_pi_pos).ne', log_sqrt two_pi_pos.le,
            log_mul two_ne_zero pi_ne_zero]; ring]
    have hlog2 : (1 / 2 : ℝ) < log 2 := by
      have h := log_lt_log (by norm_num) (show (1 / 2 : ℝ) < exp (-1 / 2) by
        linarith only [add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)])
      rw [one_div, log_inv, log_exp] at h; linarith only [h]
    have hexp : exp (-50 : ℝ) < 1 / 50 := by
      have := add_one_lt_exp (by norm_num : (50 : ℝ) ≠ 0)
      rw [exp_neg, inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith only [hlog2, log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + exp (-50)), hexp]
  have hkl : (klDiv (lossyEncoderMeasure (μ_x₀ 0) (v_x₀ 0) 1)
      (lossyIndepPrior α₀ μ₀ v₀ 1 (y₀ 0))).toReal < 3 / 20 := by
    let P := lossyEncoderMeasure (μ_x₀ 0) (v_x₀ 0) 1
    let P₁ := diagGaussianMeasure (μ₀ 0 1) (fun j ↦ lossyMeanVar 1 + lossyVarAdd (v_x₀ 0) 1 j)
    have hindep : lossyIndepPrior α₀ μ₀ v₀ 1 (y₀ 0) = (2⁻¹ : ℝ≥0) • P + (2⁻¹ : ℝ≥0) • P₁ := by
      have hvar :
          lossyVarPrior α₀ v₀ 1 (y₀ 0) = diagGaussianMeasure 0 (lossyVarAdd (v_x₀ 0) 1) := by
        rw [lossyVarPrior_def, diagGaussianMixture_def]
        exact finiteMixtureMeasure_const (α₀ (y₀ 0))
          (diagGaussianMeasure 0 (lossyVarAdd (v_x₀ 0) 1))
      have hmean : lossyMeanPrior α₀ μ₀ (y₀ 0) =
          (2⁻¹ : ℝ≥0∞) • diagGaussianMeasure (μ_x₀ 0) (fun _ ↦ lossyMeanVar 1) +
            (2⁻¹ : ℝ≥0∞) • diagGaussianMeasure (μ₀ 0 1) (fun _ ↦ lossyMeanVar 1) := by
        rw [lossyMeanPrior_def, diagGaussianMixture_def, finiteMixtureMeasure_def, Fin.sum_univ_two]
        simp only [α₀, y₀, uniformStdSimplex_weights, Fintype.card_fin, Nat.cast_ofNat,
          ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]; rfl
      rw [lossyIndepPrior_eq_conv, hvar, hmean, Measure.add_conv, Measure.conv_smul_left,
        Measure.conv_smul_left, (lossyEncoderMeasure_eq_conv (μ_x₀ 0) (v_x₀ 0) 1).symm,
        show (diagGaussianMeasure (μ₀ 0 1) (fun _ ↦ lossyMeanVar 1)) ∗
          (diagGaussianMeasure 0 (lossyVarAdd (v_x₀ 0) 1)) = P₁ by
            rw [diagGaussianMeasure_conv, add_zero]; rfl,
        ← Measure.coe_nnreal_smul (2⁻¹ : ℝ≥0) P, ← Measure.coe_nnreal_smul (2⁻¹ : ℝ≥0) P₁]
      simp only [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]; rfl
    have hcvx : klDiv P (lossyIndepPrior α₀ μ₀ v₀ 1 (y₀ 0)) ≤ (2⁻¹ : ℝ≥0) * klDiv P P₁ := by
      rw [hindep]; have := klDiv_smul_add_smul_right_le (μ := P) (ν₁ := P) (ν₂ := P₁)
        (by norm_num : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1)
      rwa [klDiv_self, mul_zero, zero_add] at this
    have hv_ne : ∀ j : Fin 1, lossyMeanVar 1 + lossyVarAdd (v_x₀ 0) 1 j ≠ 0 := fun j ↦
      ((lossyMeanVar_pos one_pos).trans_le le_self_add).ne'
    have hfin1 : klDiv P P₁ ≠ ∞ := by
      dsimp only [P, P₁]; rw [lossyEncoderMeasure_def]
      exact klDiv_diagGaussianMeasure_ne_top (μ_x₀ 0) (μ₀ 0 1) hv_ne hv_ne
    have htr1 : (klDiv P P₁).toReal = 100 / 2003 := by
      dsimp only [P, P₁]
      rw [lossyEncoderMeasure_def, toReal_klDiv_diagGaussianMeasure _ _ hv_ne hv_ne]
      simp only [Fin.sum_univ_one, NNReal.coe_add, lossyMeanVar_coe, Nat.cast_one, Real.sqrt_one,
        lossyVarAdd_apply, NNReal.coe_one, v_x₀, μ_x₀, μ₀, one_ne_zero, ↓reduceIte]; norm_num
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin1) hcvx
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, htr1, show ((2⁻¹ : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
      at htoReal; linarith only [htoReal]
  exact ⟨y₀, μ_x₀, v_x₀, α₀, μ₀, v₀, fun _ _ ↦ by norm_num [v_x₀], fun _ _ _ ↦ by
    norm_num [v₀], fun _ _ ↦ by simp [α₀], hdprod, hkl, hkl.trans hdprod⟩

section
variable {b C M d : ℕ} (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ)
  (α_t : Fin C → StdSimplex ℝ≥0 (Fin M)) (μ_t : Fin C → Fin M → Fin d → ℝ) (i : Fin b)
/-- Unnormalized lossy product responsibility $\eta_{i,m} = \alpha_{y_i, m}^{(t)}
\exp(-\|\mu_{x_i} - \mu_{y_i, m}^{(t)}\|^2 / (2\sqrt{d}))$. -/
noncomputable def lossyProdUnnorm (m : Fin M) : ℝ := ((α_t (y i)).weights m : ℝ) *
  exp (-∑ j : Fin d, (μ_x i j - μ_t (y i) m j) ^ 2 / (2 * Real.sqrt d))
/-- Definitional unfolding of `lossyProdUnnorm`. -/
theorem lossyProdUnnorm_def (m : Fin M) : lossyProdUnnorm y μ_x α_t μ_t i m =
    ((α_t (y i)).weights m : ℝ) *
      exp (-∑ j : Fin d, (μ_x i j - μ_t (y i) m j) ^ 2 / (2 * Real.sqrt d)) := by rfl
/-- Normalized lossy product responsibility simplex $\beta_i$. -/
noncomputable def lossyProdResp : StdSimplex ℝ≥0 (Fin M) where
  weights := Finsupp.equivFunOnFinite.symm fun m ↦ Real.toNNReal (lossyProdUnnorm y μ_x α_t μ_t i m)
    / ∑ m' : Fin M, Real.toNNReal (lossyProdUnnorm y μ_x α_t μ_t i m')
  nonneg _ := by simp
  total := by
    obtain ⟨m₀, hm₀⟩ := (α_t (y i)).support_weights_nonempty
    have hnn m : 0 ≤ lossyProdUnnorm y μ_x α_t μ_t i m :=
      mul_nonneg (NNReal.coe_nonneg _) (exp_pos _).le
    have hpos : 0 < ∑ m' : Fin M, lossyProdUnnorm y μ_x α_t μ_t i m' := Finset.sum_pos'
      (fun m _ ↦ hnn m) ⟨m₀, Finset.mem_univ m₀, mul_pos (NNReal.coe_pos.mpr
        (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm₀))) (exp_pos _)⟩
    have hcoe : ((∑ m' : Fin M, Real.toNNReal (lossyProdUnnorm y μ_x α_t μ_t i m') : ℝ≥0) : ℝ) =
        ∑ m' : Fin M, lossyProdUnnorm y μ_x α_t μ_t i m' := by
      rw [NNReal.coe_sum]; exact Finset.sum_congr rfl fun m' _ ↦ Real.coe_toNNReal _ (hnn m')
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (NNReal.coe_ne_zero.mp (hcoe.trans_ne hpos.ne'))
/-- Definitional unfolding of `lossyProdResp`. -/
theorem lossyProdResp_def : (lossyProdResp y μ_x α_t μ_t i).weights =
    Finsupp.equivFunOnFinite.symm fun m ↦ Real.toNNReal (lossyProdUnnorm y μ_x α_t μ_t i m) /
      ∑ m' : Fin M, Real.toNNReal (lossyProdUnnorm y μ_x α_t μ_t i m') := by rfl
/-- Real coordinate evaluation of `lossyProdResp`. -/
@[simp, grind =] theorem weights_lossyProdResp_coe_apply (m : Fin M) :
    ((lossyProdResp y μ_x α_t μ_t i).weights m : ℝ) =
      lossyProdUnnorm y μ_x α_t μ_t i m / ∑ m' : Fin M, lossyProdUnnorm y μ_x α_t μ_t i m' := by
  have hnn m' : 0 ≤ lossyProdUnnorm y μ_x α_t μ_t i m' :=
    mul_nonneg (NNReal.coe_nonneg _) (exp_pos _).le
  rw [lossyProdResp_def, Finsupp.equivFunOnFinite_symm_apply_apply, NNReal.coe_div, NNReal.coe_sum,
    Real.coe_toNNReal _ (hnn m)]
  congr 1; exact Finset.sum_congr rfl fun m' _ ↦ Real.coe_toNNReal _ (hnn m')
end

section
variable {b C M : ℕ} (y : Fin b → Fin C) (γ β : Fin b → StdSimplex ℝ≥0 (Fin M))
/-- Averaged responsibility simplex $\tilde{\gamma}_i = (\gamma_i + \beta_i) / 2$. -/
noncomputable def lossyTildeResp (i : Fin b) : StdSimplex ℝ≥0 (Fin M) :=
  simplexConvexUpdate (γ i) (β i) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
/-- Definitional unfolding of `lossyTildeResp`. -/
theorem lossyTildeResp_def (i : Fin b) : lossyTildeResp γ β i = simplexConvexUpdate (γ i) (β i)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) := by rfl
/-- Class-gated identity $\tilde{\gamma}_{i,c,m} = (\gamma_{i,c,m} + \beta_{i,c,m}) / 2$. -/
@[simp, grind =] theorem losslessClassResp_lossyTildeResp (i : Fin b) (c : Fin C) (m : Fin M) :
    losslessClassResp y (lossyTildeResp γ β) i c m =
      (losslessClassResp y γ i c m + losslessClassResp y β i c m) / 2 := by
  simp only [losslessClassResp_def, lossyTildeResp_def, weights_simplexConvexUpdate_coe_apply]
  split_ifs <;> ring
/-- Weighted responsibility simplex $\hat{\gamma}_i = (2\gamma_i + \beta_i) / 3$ for lossy means. -/
noncomputable def lossyHatResp (i : Fin b) : StdSimplex ℝ≥0 (Fin M) :=
  simplexConvexUpdate (γ i) (β i) (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1)
/-- Definitional unfolding of `lossyHatResp`. -/
theorem lossyHatResp_def (i : Fin b) : lossyHatResp γ β i = simplexConvexUpdate (γ i) (β i)
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1) := by rfl
/-- Class-gated identity $\hat{\gamma}_{i,c,m} = (2\gamma_{i,c,m} + \beta_{i,c,m}) / 3$. -/
@[simp, grind =] theorem losslessClassResp_lossyHatResp (i : Fin b) (c : Fin C) (m : Fin M) :
    losslessClassResp y (lossyHatResp γ β) i c m =
      (2 * losslessClassResp y γ i c m + losslessClassResp y β i c m) / 3 := by
  simp only [losslessClassResp_def, lossyHatResp_def, weights_simplexConvexUpdate_coe_apply]
  split_ifs <;> ring
/-- Lossy M-step mixture weight update $\alpha_{c,m}^* = \tilde{b}_{c,m} / \tilde{b}_c$. -/
noncomputable def lossyOptWeights (c : Fin C)
    (hbc : 0 < losslessClassCount y (lossyTildeResp γ β) c) : StdSimplex ℝ≥0 (Fin M) :=
  losslessOptWeights y (lossyTildeResp γ β) c hbc
/-- Definitional unfolding of `lossyOptWeights`. -/
theorem lossyOptWeights_def (c : Fin C) (hbc : 0 < losslessClassCount y (lossyTildeResp γ β) c) :
    lossyOptWeights y γ β c hbc = losslessOptWeights y (lossyTildeResp γ β) c hbc := by rfl
/-- Real coordinate evaluation of `lossyOptWeights`. -/
@[simp, grind =] theorem weights_lossyOptWeights_coe_apply (c : Fin C)
    (hbc : 0 < losslessClassCount y (lossyTildeResp γ β) c) (m : Fin M) :
    ((lossyOptWeights y γ β c hbc).weights m : ℝ) = losslessCompCount y (lossyTildeResp γ β) c m /
      losslessClassCount y (lossyTildeResp γ β) c := by
  rw [lossyOptWeights_def, weights_losslessOptWeights_coe_apply]
end

private lemma lossyClassResp_nonneg {b C M : ℕ} (y : Fin b → Fin C)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (i : Fin b) (c : Fin C) (m : Fin M) :
    0 ≤ losslessClassResp y γ i c m := by rw [losslessClassResp_def]; split_ifs <;> positivity

section
variable {b C M d : ℕ} (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ)
  (γ β : Fin b → StdSimplex ℝ≥0 (Fin M)) (c : Fin C) (m : Fin M) (j : Fin d)
/-- Lossy M-step mean update $\mu_{c,m,j}^* = \frac{1}{\hat{b}_{c,m}} \sum_{i=1}^b
\hat{\gamma}_{i,c,m} \mu_{x_i, j}$. -/
noncomputable def lossyOptMean : ℝ := losslessOptMean y μ_x (lossyHatResp γ β) c m j
/-- Definitional unfolding of `lossyOptMean`. -/
theorem lossyOptMean_def : lossyOptMean y μ_x γ β c m j =
    losslessOptMean y μ_x (lossyHatResp γ β) c m j := by rfl
end

/-- EM surrogate majorizer of `lossyDEst` with frozen $(\gamma, \beta)$. -/
noncomputable def lossyEstSurrogate {b C M d : ℕ} (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ)
    (v_x : Fin b → Fin d → ℝ≥0) (γ β : Fin b → StdSimplex ℝ≥0 (Fin M))
    (α : Fin C → StdSimplex ℝ≥0 (Fin M)) (μ : Fin C → Fin M → Fin d → ℝ)
    (v : Fin C → Fin M → Fin d → ℝ≥0) (ε : ℝ≥0) : ℝ :=
  (lossyDVar y μ_x v_x γ α μ v ε +
    (-∑ _ : Fin b, (d / 2 : ℝ) * log (π * exp 1 * Real.sqrt d) +
      ∑ i : Fin b, ∑ m : Fin M, ((β i).weights m : ℝ) *
        ((∑ j : Fin d, (μ_x i j - μ (y i) m j) ^ 2 / (2 * Real.sqrt d)) +
          (1 / 2 : ℝ) * log ((2 * π * Real.sqrt d) ^ d) -
          log (((α (y i)).weights m : ℝ) / ((β i).weights m : ℝ))))) / 2
/-- Definitional unfolding of `lossyEstSurrogate`. -/
theorem lossyEstSurrogate_def {b C M d : ℕ} (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ)
    (v_x : Fin b → Fin d → ℝ≥0) (γ β : Fin b → StdSimplex ℝ≥0 (Fin M))
    (α : Fin C → StdSimplex ℝ≥0 (Fin M)) (μ : Fin C → Fin M → Fin d → ℝ)
    (v : Fin C → Fin M → Fin d → ℝ≥0) (ε : ℝ≥0) : lossyEstSurrogate y μ_x v_x γ β α μ v ε =
    (lossyDVar y μ_x v_x γ α μ v ε +
      (-∑ _ : Fin b, (d / 2 : ℝ) * log (π * exp 1 * Real.sqrt d) +
        ∑ i : Fin b, ∑ m : Fin M, ((β i).weights m : ℝ) *
          ((∑ j : Fin d, (μ_x i j - μ (y i) m j) ^ 2 / (2 * Real.sqrt d)) +
            (1 / 2 : ℝ) * log ((2 * π * Real.sqrt d) ^ d) -
            log (((α (y i)).weights m : ℝ) / ((β i).weights m : ℝ))))) / 2 := by rfl

private lemma log_eq_sub_one_iff_of_pos {r : ℝ} (hr : 0 < r) : log r = r - 1 ↔ r = 1 :=
  ⟨fun h ↦ by_contra fun hne ↦ by
    have := add_one_lt_exp (log_ne_zero_of_pos_of_ne_one hr hne); rw [exp_log hr] at this; linarith,
   fun h ↦ by subst h; simp⟩

/-- Exact majorization `lossyDEst ≤ lossyEstSurrogate` with equality iff `β = lossyProdResp`. -/
theorem lossyDEst_le_lossyEstSurrogate {b C M d : ℕ} (hd : 0 < d) (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0) (γ β : Fin b → StdSimplex ℝ≥0 (Fin M))
    {α : Fin C → StdSimplex ℝ≥0 (Fin M)}
    (hsupp : ∀ i m, 0 < (β i).weights m → 0 < (α (y i)).weights m)
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) (ε : ℝ≥0) :
    lossyDEst y μ_x v_x γ α μ v ε ≤ lossyEstSurrogate y μ_x v_x γ β α μ v ε ∧
    (lossyDEst y μ_x v_x γ α μ v ε = lossyEstSurrogate y μ_x v_x γ β α μ v ε ↔
      β = lossyProdResp y μ_x α μ) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hbase : 0 < (2 * π * Real.sqrt d) ^ d := by positivity
  let term i m : ℝ := (∑ j : Fin d, (μ_x i j - μ (y i) m j) ^ 2 / (2 * Real.sqrt d)) +
    (1 / 2 : ℝ) * log ((2 * π * Real.sqrt d) ^ d) -
    log (((α (y i)).weights m : ℝ) / ((β i).weights m : ℝ))
  let S i : ℝ := ∑ m : Fin M, ((α (y i)).weights m : ℝ) * lossySimpProdIntegral (μ_x i) (μ (y i) m)
  have hS_pos i : 0 < S i := by
    obtain ⟨m₀, hm₀⟩ := (β i).support_weights_nonempty
    exact Finset.sum_pos' (fun m _ ↦ mul_nonneg (NNReal.coe_nonneg _)
      (lossySimpProdIntegral_pos hd _ _).le) ⟨m₀, Finset.mem_univ m₀, mul_pos (NNReal.coe_pos.mpr
        (hsupp i m₀ (pos_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm₀))))
        (lossySimpProdIntegral_pos hd _ _)⟩
  have hpt i m : ((β i).weights m : ℝ) * (-log (S i) - term i m) ≤
      ((α (y i)).weights m : ℝ) * lossySimpProdIntegral (μ_x i) (μ (y i) m) / S i -
        ((β i).weights m : ℝ) ∧
      (((β i).weights m : ℝ) * (-log (S i) - term i m) = ((α (y i)).weights m : ℝ) *
        lossySimpProdIntegral (μ_x i) (μ (y i) m) / S i - ((β i).weights m : ℝ) ↔
        ((β i).weights m : ℝ) = ((α (y i)).weights m : ℝ) *
          lossySimpProdIntegral (μ_x i) (μ (y i) m) / S i) := by
    by_cases hβ0 : (β i).weights m = 0
    · simp only [show ((β i).weights m : ℝ) = 0 by simp [hβ0], zero_mul, sub_zero]
      exact ⟨div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (lossySimpProdIntegral_pos hd _ _).le)
        (hS_pos i).le, by simp⟩
    · have hβp : 0 < ((β i).weights m : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hβ0)
      have hαp : 0 < ((α (y i)).weights m : ℝ) :=
        NNReal.coe_pos.mpr (hsupp i m (pos_iff_ne_zero.mpr hβ0))
      have htp := lossySimpProdIntegral_pos hd (μ_x i) (μ (y i) m)
      set r := ((α (y i)).weights m : ℝ) * lossySimpProdIntegral (μ_x i) (μ (y i) m) /
        (((β i).weights m : ℝ) * S i)
      have hrp : 0 < r := div_pos (mul_pos hαp htp) (mul_pos hβp (hS_pos i))
      have hlr : log r = -log (S i) - term i m := by
        dsimp only [r, term]
        rw [log_div (mul_pos hαp htp).ne' (mul_pos hβp (hS_pos i)).ne', log_mul hαp.ne' htp.ne',
          log_mul hβp.ne' (hS_pos i).ne', lossySimpProdIntegral_def,
          log_div (exp_pos _).ne' (sqrt_pos.mpr hbase).ne', log_exp, log_sqrt hbase.le,
          log_div hαp.ne' hβp.ne']; ring
      rw [← hlr, ← show ((β i).weights m : ℝ) * (r - 1) = ((α (y i)).weights m : ℝ) *
        lossySimpProdIntegral (μ_x i) (μ (y i) m) / S i - ((β i).weights m : ℝ) by
          dsimp only [r]; rw [mul_sub, mul_one]; field_simp [hβp.ne']]
      refine ⟨mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hrp) hβp.le, ?_⟩
      rw [mul_right_inj' hβp.ne', log_eq_sub_one_iff_of_pos hrp]
      dsimp only [r]; rw [div_eq_one_iff_eq (mul_pos hβp (hS_pos i)).ne',
        eq_div_iff (hS_pos i).ne', eq_comm]
  have hrow i : -log (S i) ≤ ∑ m : Fin M, ((β i).weights m : ℝ) * term i m ∧
      (-log (S i) = ∑ m : Fin M, ((β i).weights m : ℝ) * term i m ↔
        β i = lossyProdResp y μ_x α μ i) := by
    have hβ1 : ∑ m : Fin M, ((β i).weights m : ℝ) = 1 := by exact_mod_cast (β i).total_of_fintype
    have hrhs : ∑ m : Fin M, (((α (y i)).weights m : ℝ) *
        lossySimpProdIntegral (μ_x i) (μ (y i) m) / S i - ((β i).weights m : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, div_self (hS_pos i).ne', hβ1, sub_self]
    have hlhs : ∑ m : Fin M, ((β i).weights m : ℝ) * (-log (S i) - term i m) =
        -log (S i) - ∑ m : Fin M, ((β i).weights m : ℝ) * term i m := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hβ1, one_mul]
    have hpe m : ((α (y i)).weights m : ℝ) * lossySimpProdIntegral (μ_x i) (μ (y i) m) / S i =
        ((lossyProdResp y μ_x α μ i).weights m : ℝ) := by
      rw [weights_lossyProdResp_coe_apply, show S i =
        (∑ m', lossyProdUnnorm y μ_x α μ i m') / sqrt ((2 * π * Real.sqrt d) ^ d) by
          simp only [S, lossySimpProdIntegral_def, lossyProdUnnorm_def, mul_div_assoc',
            ← Finset.sum_div]]
      rw [lossySimpProdIntegral_def, lossyProdUnnorm_def, ← mul_div_assoc,
        div_div_div_cancel_right₀ (sqrt_pos.mpr hbase).ne']
    refine ⟨by linarith only [hlhs, (Finset.sum_le_sum fun m _ ↦ (hpt i m).1).trans_eq hrhs], ?_⟩
    rw [show (-log (S i) = ∑ m, ((β i).weights m : ℝ) * term i m) ↔
      ∑ m, ((β i).weights m : ℝ) * (-log (S i) - term i m) = ∑ m, (((α (y i)).weights m : ℝ) *
        lossySimpProdIntegral (μ_x i) (μ (y i) m) / S i - ((β i).weights m : ℝ)) by
          rw [hlhs, hrhs]; exact sub_eq_zero.symm,
      Finset.sum_eq_sum_iff_of_le fun m _ ↦ (hpt i m).1]
    exact (forall₂_congr fun m _ ↦ (hpt i m).2.trans (by rw [hpe m])).trans
      ⟨fun h ↦ StdSimplex.ext (Finsupp.ext fun m ↦ NNReal.eq (h m (Finset.mem_univ m))),
        fun h m _ ↦ by rw [h]⟩
  have hdiff : lossyEstSurrogate y μ_x v_x γ β α μ v ε - lossyDEst y μ_x v_x γ α μ v ε =
      2⁻¹ * ∑ i : Fin b, ((∑ m : Fin M, ((β i).weights m : ℝ) * term i m) - (-log (S i))) := by
    rw [lossyEstSurrogate_def, lossyDEst_def, lossyDProd_def, show -∑ i : Fin b,
      ((d / 2 : ℝ) * log (π * exp 1 * Real.sqrt d) + log (S i)) =
      -∑ _ : Fin b, (d / 2 : ℝ) * log (π * exp 1 * Real.sqrt d) + ∑ i : Fin b, (-log (S i)) by
        simp_rw [Finset.sum_add_distrib, neg_add, Finset.sum_neg_distrib]]
    simp_rw [Finset.sum_sub_distrib, term, S]; ring
  have hnn : 0 ≤ ∑ i : Fin b, ((∑ m : Fin M, ((β i).weights m : ℝ) * term i m) - (-log (S i))) :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hrow i).1
  refine ⟨by linarith only [hdiff, mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) hnn], ?_⟩
  rw [eq_comm, ← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right (by norm_num : (2⁻¹ : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hrow i).1]
  exact (forall₂_congr fun i _ ↦ sub_eq_zero.trans (eq_comm.trans (hrow i).2)).trans
    ⟨fun h ↦ funext fun i ↦ h i (Finset.mem_univ i), fun h i _ ↦ by rw [h]⟩

private lemma mul_log_div_eq {g a : ℝ} (hg : 0 ≤ g) (ha : 0 < a) :
    g * log (a / g) = g * log a - g * log g := by
  rcases eq_or_lt_of_le hg with rfl | h <;> [simp; rw [log_div ha.ne' h.ne', mul_sub]]

private lemma sum_lossyClassResp_mul {b C M : ℕ} (y : Fin b → Fin C)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (F : Fin b → Fin C → Fin M → ℝ) :
    ∑ i : Fin b, ∑ m : Fin M, ((γ i).weights m : ℝ) * F i (y i) m =
      ∑ c : Fin C, ∑ m : Fin M, ∑ i : Fin b, losslessClassResp y γ i c m * F i c m := by
  symm; rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [losslessClassResp_def, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

private lemma sum_mul_sub_sq_decomp {b : ℕ} (w x : Fin b → ℝ) {W : ℝ}
    (hW : W = ∑ i : Fin b, w i) (hW0 : W ≠ 0) (μ : ℝ) : ∑ i : Fin b, w i * (x i - μ) ^ 2 =
      ∑ i : Fin b, w i * (x i - (∑ i' : Fin b, w i' * x i') / W) ^ 2 +
        W * (μ - (∑ i' : Fin b, w i' * x i') / W) ^ 2 := by
  set μs := (∑ i' : Fin b, w i' * x i') / W
  have hpt i : w i * (x i - μ) ^ 2 =
      w i * (x i - μs) ^ 2 + 2 * (μs - μ) * (w i * x i - w i * μs) + w i * (μ - μs) ^ 2 := by ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← hW, show (∑ i : Fin b, w i * x i) - W * μs = 0 by
      dsimp [μs]; rw [mul_div_cancel₀ _ hW0, sub_self], mul_zero, add_zero]

private lemma mul_log_add_div_min {a s v : ℝ} (ha : 0 < a) (hs : 0 < s) (hv : 0 < v) :
    (a * log (s / a) + s / (s / a) ≤ a * log v + s / v) ∧
    (a * log v + s / v = a * log (s / a) + s / (s / a) ↔ v = s / a) := by
  set vs := s / a; have hvs : 0 < vs := div_pos hs ha; have hr : 0 < vs / v := div_pos hvs hv
  have hdiff : (a * log v + s / v) - (a * log vs + s / vs) = a * (vs / v - 1 - log (vs / v)) := by
    rw [div_div_cancel₀ hs.ne', show s / v = a * (vs / v) by
      dsimp [vs]; rw [← mul_div_assoc, mul_div_cancel₀ _ ha.ne'], log_div hvs.ne' hv.ne']; ring
  refine ⟨by linarith only [hdiff, mul_nonneg ha.le (sub_nonneg.mpr (log_le_sub_one_of_pos hr))],
    ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  have h0 : a * (vs / v - 1 - log (vs / v)) = 0 := by linarith only [hdiff, heq]
  have h1 := (mul_eq_zero.mp h0).resolve_left ha.ne'
  exact ((div_eq_one_iff_eq hv.ne').mp ((log_eq_sub_one_iff_of_pos hr).mp (by linarith))).symm

private lemma compCount_convex_pos {b C M : ℕ} (y : Fin b → Fin C)
    (γ β : Fin b → StdSimplex ℝ≥0 (Fin M)) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    {c : Fin C} {m : Fin M} (hb : 0 < losslessCompCount y γ c m) :
    0 < losslessCompCount y (fun i ↦ simplexConvexUpdate (γ i) (β i) hη0 hη1.le) c m := by
  refine lt_of_lt_of_le (mul_pos (sub_pos.mpr hη1) hb) ?_
  simp only [losslessCompCount_def, losslessClassResp_def, weights_simplexConvexUpdate_coe_apply,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    split_ifs <;> [exact le_add_of_nonneg_right (mul_nonneg hη0 (NNReal.coe_nonneg _)); linarith]

private lemma lossyEstSurrogate_decomp {b C M d : ℕ} (hd : 0 < d) (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0) (γ β : Fin b → StdSimplex ℝ≥0 (Fin M))
    {α : Fin C → StdSimplex ℝ≥0 (Fin M)} (hα : ∀ c m, 0 < (α c).weights m)
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    lossyEstSurrogate y μ_x v_x γ β α μ v ε = 2⁻¹ * ((∑ i : Fin b, ∑ m : Fin M,
      ((γ i).weights m : ℝ) * (log ((γ i).weights m : ℝ) + 2⁻¹ * ∑ j : Fin d,
        (-log ((v_x i j : ℝ) + ε) - 1))) - (∑ _ : Fin b, (d / 2 : ℝ) * log (π * exp 1 *
      Real.sqrt d)) + ∑ i : Fin b, ∑ m : Fin M, ((β i).weights m : ℝ) * ((1 / 2 : ℝ) *
        log ((2 * π * Real.sqrt d) ^ d) + log ((β i).weights m : ℝ))) +
      ∑ c : Fin C, (-∑ m : Fin M, losslessCompCount y (lossyTildeResp γ β) c m *
        log ((α c).weights m : ℝ)) + (3 / (4 * Real.sqrt d)) * ∑ c : Fin C, ∑ m : Fin M,
        ∑ j : Fin d, ∑ i : Fin b, losslessClassResp y (lossyHatResp γ β) i c m *
          (μ_x i j - μ c m j) ^ 2 + 4⁻¹ * ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d,
        (losslessCompCount y γ c m * log ((v c m j : ℝ) + ε) +
          (∑ i : Fin b, losslessClassResp y γ i c m * ((v_x i j : ℝ) + ε)) /
            ((v c m j : ℝ) + ε)) := by
  have hsd : (Real.sqrt d) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)).ne'
  have hε' : (0 : ℝ) < ε := hε
  let Fγ i c m : ℝ := -log ((α c).weights m : ℝ) + ((∑ j : Fin d, (μ_x i j - μ c m j) ^ 2) /
    Real.sqrt d + 2⁻¹ * ∑ j : Fin d, (log ((v c m j : ℝ) + ε) + ((v_x i j : ℝ) + ε) /
    ((v c m j : ℝ) + ε)))
  let Fβ i c m : ℝ :=
    -log ((α c).weights m : ℝ) + ∑ j : Fin d, (μ_x i j - μ c m j) ^ 2 / (2 * Real.sqrt d)
  let Vterm c m j : ℝ := losslessCompCount y γ c m * log ((v c m j : ℝ) + ε) +
    (∑ i : Fin b, losslessClassResp y γ i c m * ((v_x i j : ℝ) + ε)) / ((v c m j : ℝ) + ε)
  rw [lossyEstSurrogate_def, lossyDVar_def]
  have hγt i m : ((γ i).weights m : ℝ) * (lossySingleKL (μ_x i) (v_x i) (μ (y i) m)
      (v (y i) m) ε - log (((α (y i)).weights m : ℝ) / ((γ i).weights m : ℝ))) =
      ((γ i).weights m : ℝ) * (log ((γ i).weights m : ℝ) + 2⁻¹ * ∑ j : Fin d,
        (-log ((v_x i j : ℝ) + ε) - 1)) + ((γ i).weights m : ℝ) * Fγ i (y i) m := by
    rw [lossySingleKL_eq hd _ _ _ _ hε, mul_sub,
      mul_log_div_eq (NNReal.coe_nonneg _) (NNReal.coe_pos.mpr (hα (y i) m)),
      show ∑ j : Fin d, (log (((v (y i) m j : ℝ) + ε) / ((v_x i j : ℝ) + ε)) +
        ((v_x i j : ℝ) + ε) / ((v (y i) m j : ℝ) + ε) - 1) = ∑ j : Fin d, ((-log ((v_x i j : ℝ) +
        ε) - 1) + (log ((v (y i) m j : ℝ) + ε) + ((v_x i j : ℝ) + ε) / ((v (y i) m j : ℝ) + ε)))
        from Finset.sum_congr rfl fun j _ ↦ (by rw [log_div (by positivity) (by positivity)]; ring),
      Finset.sum_add_distrib, one_div]; dsimp only [Fγ]; ring
  have hβt i m : ((β i).weights m : ℝ) * ((∑ j : Fin d, (μ_x i j - μ (y i) m j) ^ 2 /
      (2 * Real.sqrt d)) + (1 / 2 : ℝ) * log ((2 * π * Real.sqrt d) ^ d) -
      log (((α (y i)).weights m : ℝ) / ((β i).weights m : ℝ))) = ((β i).weights m : ℝ) *
      ((1 / 2 : ℝ) * log ((2 * π * Real.sqrt d) ^ d) + log ((β i).weights m : ℝ)) +
      ((β i).weights m : ℝ) * Fβ i (y i) m := by
    dsimp only [Fβ]
    rw [mul_sub, mul_log_div_eq (NNReal.coe_nonneg _) (NNReal.coe_pos.mpr (hα (y i) m))]; ring
  simp_rw [hγt, hβt, Finset.sum_add_distrib, sum_lossyClassResp_mul y γ Fγ,
    sum_lossyClassResp_mul y β Fβ]
  have hγs c m : ∑ i : Fin b, losslessClassResp y γ i c m * Fγ i c m =
      -(losslessCompCount y γ c m * log ((α c).weights m : ℝ)) + ((∑ j : Fin d, ∑ i : Fin b,
        losslessClassResp y γ i c m * (μ_x i j - μ c m j) ^ 2) / Real.sqrt d +
        2⁻¹ * ∑ j : Fin d, Vterm c m j) := by
    dsimp only [Fγ, Vterm]; simp_rw [mul_add, Finset.sum_add_distrib, mul_neg,
      Finset.sum_neg_distrib, ← Finset.sum_mul, ← losslessCompCount_def]; congr 1
    refine congrArg₂ (· + ·)
      (by simp_rw [mul_div_assoc', Finset.mul_sum, ← Finset.sum_div]; rw [Finset.sum_comm]) ?_
    simp_rw [mul_left_comm _ (2⁻¹ : ℝ), ← Finset.mul_sum]; congr 1
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg₂ (· + ·)
      (by rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (by rw [← Finset.sum_mul, ← losslessCompCount_def]))
      (by rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (by
            simp_rw [mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib,
              ← Finset.sum_mul, ← losslessCompCount_def]))
  have hβs c m : ∑ i : Fin b, losslessClassResp y β i c m * Fβ i c m =
      -(losslessCompCount y β c m * log ((α c).weights m : ℝ)) + (∑ j : Fin d, ∑ i : Fin b,
        losslessClassResp y β i c m * (μ_x i j - μ c m j) ^ 2) / (2 * Real.sqrt d) := by
    dsimp only [Fβ]; simp_rw [mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib,
      ← Finset.sum_mul, ← losslessCompCount_def]; congr 1
    simp_rw [Finset.mul_sum, mul_div_assoc', ← Finset.sum_div]; rw [Finset.sum_comm]
  simp_rw [hγs, hβs, Finset.sum_add_distrib]
  have hαc : 2⁻¹ * (∑ c : Fin C, ∑ m : Fin M, -(losslessCompCount y γ c m *
        log ((α c).weights m : ℝ))) + 2⁻¹ * (∑ c : Fin C, ∑ m : Fin M,
        -(losslessCompCount y β c m * log ((α c).weights m : ℝ))) = ∑ c : Fin C, (-∑ m : Fin M,
      losslessCompCount y (lossyTildeResp γ β) c m * log ((α c).weights m : ℝ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [losslessCompCount_def, losslessClassResp_lossyTildeResp, ← Finset.sum_div,
      Finset.sum_add_distrib]; ring
  have hμc : 2⁻¹ * (∑ c : Fin C, ∑ m : Fin M, (∑ j : Fin d, ∑ i : Fin b,
        losslessClassResp y γ i c m * (μ_x i j - μ c m j) ^ 2) / Real.sqrt d) +
      2⁻¹ * (∑ c : Fin C, ∑ m : Fin M, (∑ j : Fin d, ∑ i : Fin b,
        losslessClassResp y β i c m * (μ_x i j - μ c m j) ^ 2) / (2 * Real.sqrt d)) =
      (3 / (4 * Real.sqrt d)) * ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d, ∑ i : Fin b,
        losslessClassResp y (lossyHatResp γ β) i c m * (μ_x i j - μ c m j) ^ 2 := by
    simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [losslessClassResp_lossyHatResp]; field_simp [hsd]; ring
  have hVc : 2⁻¹ * ∑ c : Fin C, ∑ m : Fin M, (2⁻¹ : ℝ) * ∑ j : Fin d, Vterm c m j =
      4⁻¹ * ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d, Vterm c m j := by
    simp only [← Finset.mul_sum]; ring
  dsimp only [Vterm] at hVc ⊢
  simp only [Finset.sum_add_distrib, mul_add, mul_sub, mul_neg,
    show ∀ x : ℝ, x / 2 = 2⁻¹ * x from fun x ↦ by ring] at hαc hμc hVc ⊢
  linarith only [hαc, hμc, hVc]

private lemma sum3_eq_zero {C M d : ℕ} {f : Fin C → Fin M → Fin d → ℝ}
    (hf : ∀ c m j, 0 ≤ f c m j) (h : ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d, f c m j = 0)
    (c : Fin C) (m : Fin M) (j : Fin d) : f c m j = 0 := by
  have hc := (Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦ Finset.sum_nonneg fun m' _ ↦
    Finset.sum_nonneg fun j' _ ↦ hf c' m' j').mp h c (Finset.mem_univ c)
  have hm := (Finset.sum_eq_zero_iff_of_nonneg fun m' _ ↦ Finset.sum_nonneg fun j' _ ↦
    hf c m' j').mp hc m (Finset.mem_univ m)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hf c m j').mp hm j (Finset.mem_univ j)

/-- Closed-form M-step global optimality for `lossyEstSurrogate`: `α* = lossyOptWeights`,
`μ* = lossyOptMean` (with $\hat{\gamma} = (2\gamma + \beta)/3$), and `v* = lossyOptVar`
(canceling $\varepsilon$ cleanly). -/
theorem lossyEstSurrogate_mStep_optimality {b C M d : ℕ} [NeZero M] (hd : 0 < d)
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) {v_x : Fin b → Fin d → ℝ≥0}
    (hv_x : ∀ i j, v_x i j ≠ 0) (γ β : Fin b → StdSimplex ℝ≥0 (Fin M))
    (hb : ∀ c m, 0 < losslessCompCount y γ c m) {ε : ℝ≥0} (hε : 0 < ε) :
    let tildeγ := lossyTildeResp γ β
    let htilde_bc (c : Fin C) : 0 < losslessClassCount y tildeγ c := by
      rw [losslessClassCount_def]; exact Finset.sum_pos
        (fun m _ ↦ compCount_convex_pos y γ β (by norm_num) (by norm_num) (hb c m))
        Finset.univ_nonempty
    let α_star (c : Fin C) := lossyOptWeights y γ β c (htilde_bc c)
    let μ_star := lossyOptMean y μ_x γ β; let v_star := lossyOptVar y v_x γ
    (∀ c m j, v_star c m j ≠ 0) ∧
    (∀ α μ v, (∀ c m, 0 < (α c).weights m) →
      lossyEstSurrogate y μ_x v_x γ β α_star μ_star v_star ε ≤
        lossyEstSurrogate y μ_x v_x γ β α μ v ε ∧
      (lossyEstSurrogate y μ_x v_x γ β α μ v ε =
          lossyEstSurrogate y μ_x v_x γ β α_star μ_star v_star ε ↔
        α = α_star ∧ μ = μ_star ∧ v = v_star)) := by
  intro tildeγ htilde_bc α_star μ_star v_star
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hκ : 0 < 3 / (4 * Real.sqrt d) := div_pos (by norm_num) (mul_pos (by norm_num) hsd)
  have htp c m : 0 < losslessCompCount y tildeγ c m :=
    compCount_convex_pos y γ β (by norm_num) (by norm_num) (hb c m)
  have hhp c m : 0 < losslessCompCount y (lossyHatResp γ β) c m :=
    compCount_convex_pos y γ β (by norm_num) (by norm_num) (hb c m)
  have hαsp c m : 0 < (α_star c).weights m := by
    rw [← NNReal.coe_pos, weights_lossyOptWeights_coe_apply]; exact div_pos (htp c m) (htilde_bc c)
  have hvsc c m j : (v_star c m j : ℝ) =
      (∑ i : Fin b, losslessClassResp y γ i c m * (v_x i j : ℝ)) / losslessCompCount y γ c m := by
    dsimp only [v_star]; rw [lossyOptVar_def, Real.coe_toNNReal _ (div_nonneg (Finset.sum_nonneg
      fun i _ ↦ mul_nonneg (lossyClassResp_nonneg y γ i c m) (NNReal.coe_nonneg _)) (hb c m).le)]
  refine ⟨fun c m j ↦ lossyOptVar_ne_zero y hv_x γ (hb c m) j, fun α μ v hα ↦ ?_⟩
  rw [lossyEstSurrogate_decomp hd y μ_x v_x γ β hα μ v hε,
    lossyEstSurrogate_decomp hd y μ_x v_x γ β hαsp μ_star v_star hε]
  let wγ := losslessClassResp y γ; let wH := losslessClassResp y (lossyHatResp γ β)
  let bγ := losslessCompCount y γ; let bH := losslessCompCount y (lossyHatResp γ β)
  let A (α' : Fin C → StdSimplex ℝ≥0 (Fin M)) :=
    ∑ c : Fin C, (-∑ m : Fin M, losslessCompCount y tildeγ c m * log ((α' c).weights m : ℝ))
  let M_obj (μ' : Fin C → Fin M → Fin d → ℝ) := (3 / (4 * Real.sqrt d)) * ∑ c : Fin C,
    ∑ m : Fin M, ∑ j : Fin d, ∑ i : Fin b, wH i c m * (μ_x i j - μ' c m j) ^ 2
  let V_obj (v' : Fin C → Fin M → Fin d → ℝ≥0) := ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d,
    (bγ c m * log ((v' c m j : ℝ) + ε) +
      (∑ i : Fin b, wγ i c m * ((v_x i j : ℝ) + ε)) / ((v' c m j : ℝ) + ε))
  have hαm c := losslessOptWeights_min y tildeγ c (htp c) (hα c)
  have hsumα : A α_star ≤ A α := Finset.sum_le_sum fun c _ ↦ (hαm c).1
  have hμd : ∑ c, ∑ m, ∑ j, ∑ i, wH i c m * (μ_x i j - μ c m j) ^ 2 -
      ∑ c, ∑ m, ∑ j, ∑ i, wH i c m * (μ_x i j - μ_star c m j) ^ 2 =
      ∑ c, ∑ m, ∑ j, bH c m * (μ c m j - μ_star c m j) ^ 2 := by
    simp_rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hms : μ_star c m j = (∑ i' : Fin b, wH i' c m * μ_x i' j) / bH c m := by
      dsimp only [μ_star, wH, bH]; rw [lossyOptMean_def, losslessOptMean_def]
    rw [Finset.sum_sub_distrib, sum_mul_sub_sq_decomp (fun i ↦ wH i c m) (fun i ↦ μ_x i j)
      (losslessCompCount_def y (lossyHatResp γ β) c m) (hhp c m).ne' (μ c m j), ← hms]; ring
  have hμnn c m j : 0 ≤ bH c m * (μ c m j - μ_star c m j) ^ 2 :=
    mul_nonneg (hhp c m).le (sq_nonneg _)
  have hμsum_nn :
      0 ≤ ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d, bH c m * (μ c m j - μ_star c m j) ^ 2 :=
    Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun j _ ↦ hμnn c m j
  have hμle : M_obj μ_star ≤ M_obj μ :=
    mul_le_mul_of_nonneg_left (by linarith only [hμd, hμsum_nn]) hκ.le
  have hs_pos c m j : 0 < ∑ i : Fin b, wγ i c m * ((v_x i j : ℝ) + ε) :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (lossyClassResp_nonneg y γ i c m) (by positivity)) (by
      by_contra! hle
      obtain ⟨i₀, hi₀, hpos₀⟩ : ∃ i ∈ (Finset.univ : Finset (Fin b)), 0 < wγ i c m := by
        by_contra! h'
        exact (hb c m).not_ge (by rw [losslessCompCount_def]; exact Finset.sum_nonpos h')
      exact (hle i₀ hi₀).not_gt (mul_pos hpos₀ (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) hε)))
  have hs_div c m j : (∑ i : Fin b, wγ i c m * ((v_x i j : ℝ) + ε)) / bγ c m =
      (v_star c m j : ℝ) + ε := by
    simp only [wγ, bγ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← losslessCompCount_def]
    rw [add_div, mul_div_cancel_left₀ _ (hb c m).ne', hvsc c m j]
  have hv_pt c m j := mul_log_add_div_min (hb c m) (hs_pos c m j)
    (add_pos_of_nonneg_of_pos (NNReal.coe_nonneg (v c m j)) hε)
  have hptv c m j := (hs_div c m j) ▸ (hv_pt c m j).1
  have hsumv : V_obj v_star ≤ V_obj v := Finset.sum_le_sum fun c _ ↦
    Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun j _ ↦ hptv c m j
  change _ + A α_star + M_obj μ_star + 4⁻¹ * V_obj v_star ≤ _ + A α + M_obj μ + 4⁻¹ * V_obj v ∧
    (_ + A α + M_obj μ + 4⁻¹ * V_obj v = _ + A α_star + M_obj μ_star + 4⁻¹ * V_obj v_star ↔ _)
  refine ⟨by linarith only [hsumα, hμle, hsumv],
    ⟨fun heq ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ by subst h1; subst h2; subst h3; rfl⟩⟩
  have heqα : A α = A α_star := by linarith only [heq, hsumα, hμle, hsumv]
  have heqμ : M_obj μ = M_obj μ_star := by linarith only [heq, hsumα, hμle, hsumv]
  have heqv : V_obj v = V_obj v_star := by linarith only [heq, hsumα, hμle, hsumv]
  have hα_eq : α = α_star := funext fun c ↦ (hαm c).2.mp
    ((Finset.sum_eq_sum_iff_of_le fun c' _ ↦ (hαm c').1).mp heqα.symm c (Finset.mem_univ c)).symm
  have hμ0 : ∑ c, ∑ m, ∑ j, bH c m * (μ c m j - μ_star c m j) ^ 2 = 0 :=
    mul_left_cancel₀ hκ.ne' (by
      have hm : (3 / (4 * Real.sqrt d)) * ∑ c, ∑ m, ∑ j, bH c m * (μ c m j - μ_star c m j) ^ 2 =
          M_obj μ - M_obj μ_star := by dsimp [M_obj]; rw [← hμd]; ring
      linarith only [heqμ, hm] : (3 / (4 * Real.sqrt d)) * _ = (3 / (4 * Real.sqrt d)) * 0)
  have hμ_eq : μ = μ_star := funext fun c ↦ funext fun m ↦ funext fun j ↦ sub_eq_zero.mp
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp (sum3_eq_zero hμnn hμ0 c m j)).resolve_left (hhp c m).ne'))
  have hvc := (Finset.sum_eq_sum_iff_of_le fun c' _ ↦ Finset.sum_le_sum fun m' _ ↦
    Finset.sum_le_sum fun j' _ ↦ hptv c' m' j').mp heqv.symm
  refine ⟨hα_eq, hμ_eq, funext fun c ↦ funext fun m ↦ funext fun j ↦ NNReal.eq ?_⟩
  have hvm := (Finset.sum_eq_sum_iff_of_le fun m' _ ↦ Finset.sum_le_sum fun j' _ ↦
    hptv c m' j').mp (hvc c (Finset.mem_univ c)) m (Finset.mem_univ m)
  have hvj := (Finset.sum_eq_sum_iff_of_le fun j' _ ↦ hptv c m j').mp hvm j (Finset.mem_univ j)
  rw [← hs_div c m j] at hvj
  have hve := (hv_pt c m j).2.mp hvj.symm; rw [hs_div c m j] at hve; exact add_right_cancel hve

/-- Compiling counterexample (`b = 2, C = 1, M = 2, d = 1, ε = 1`) refuting raw mean stationarity
$\partial D_{\mathrm{est}} / \partial \mu_{0,0,0} = 0$ at `lossyOptMean`: at `x₀ = lossyOptMean`,
the derivative of `lossyDEst` with respect to `μ_{0,0,0}` is strictly negative. -/
theorem lossyDEst_raw_mean_stationarity_counterexample :
    let y₀ : Fin 2 → Fin 1 := fun _ ↦ 0
    let μ_x₀ : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 0 else 2
    let v_x₀ : Fin 2 → Fin 1 → ℝ≥0 := fun _ _ ↦ 1
    let α₀ : Fin 1 → StdSimplex ℝ≥0 (Fin 2) := fun _ ↦ uniformStdSimplex (Fin 2)
    let γ₀ : Fin 2 → StdSimplex ℝ≥0 (Fin 2) := fun _ ↦ uniformStdSimplex (Fin 2)
    let μ₀ : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ m _ ↦ if m = 0 then 0 else 2
    let μWith (x : ℝ) : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ m _ ↦ if m = 0 then x else 2
    let v₀ : Fin 1 → Fin 2 → Fin 1 → ℝ≥0 := fun _ _ _ ↦ 1
    let β₀ := lossyProdResp y₀ μ_x₀ α₀ μ₀; let x₀ := lossyOptMean y₀ μ_x₀ γ₀ β₀ 0 0 0
    x₀ = (2 + 2 * ((β₀ 1).weights 0 : ℝ)) / 3 ∧
    deriv (fun x : ℝ ↦ lossyDEst y₀ μ_x₀ v_x₀ γ₀ α₀ (μWith x) v₀ 1) x₀ < 0 ∧
    deriv (fun x : ℝ ↦ lossyDEst y₀ μ_x₀ v_x₀ γ₀ α₀ (μWith x) v₀ 1) x₀ ≠ 0 := by
  intro y₀ μ_x₀ v_x₀ α₀ γ₀ μ₀ μWith v₀ β₀ x₀
  have hβ0 : ((β₀ 0).weights 0 : ℝ) = 1 / (1 + exp (-2)) := by
    rw [weights_lossyProdResp_coe_apply, Fin.sum_univ_two]
    simp only [lossyProdUnnorm_def, y₀, μ_x₀, α₀, μ₀, uniformStdSimplex_weights,
      Fintype.card_fin, Nat.cast_ofNat, NNReal.coe_inv, NNReal.coe_ofNat, Fin.sum_univ_one,
      ↓reduceIte, sub_self, zero_pow two_ne_zero, zero_div, neg_zero, exp_zero, Nat.cast_one,
      Real.sqrt_one, mul_one, one_ne_zero, zero_sub, even_two, Even.neg_pow]
    rw [show (2⁻¹ : ℝ) / (2⁻¹ + 2⁻¹ * exp (-((2 : ℝ) ^ 2 / 2))) = (2⁻¹ * 1) / (2⁻¹ * (1 + exp (-2)))
      by norm_num; ring, mul_div_mul_left _ _ (by norm_num)]
  have hβ1 : ((β₀ 1).weights 0 : ℝ) = exp (-2) / (1 + exp (-2)) := by
    rw [weights_lossyProdResp_coe_apply, Fin.sum_univ_two]
    simp only [lossyProdUnnorm_def, y₀, μ_x₀, α₀, μ₀, uniformStdSimplex_weights,
      Fintype.card_fin, Nat.cast_ofNat, NNReal.coe_inv, NNReal.coe_ofNat, Fin.sum_univ_one,
      one_ne_zero, ↓reduceIte, sub_zero, Nat.cast_one, Real.sqrt_one, mul_one, sub_self,
      zero_pow two_ne_zero, zero_div, neg_zero, exp_zero]
    rw [show (2⁻¹ : ℝ) * exp (-((2 : ℝ) ^ 2 / 2)) / (2⁻¹ * exp (-((2 : ℝ) ^ 2 / 2)) + 2⁻¹) =
      (2⁻¹ * exp (-2)) / (2⁻¹ * (1 + exp (-2))) by norm_num; ring,
      mul_div_mul_left _ _ (by norm_num)]
  have hβs : ((β₀ 0).weights 0 : ℝ) + ((β₀ 1).weights 0 : ℝ) = 1 := by
    rw [hβ0, hβ1, ← add_div, div_self (by positivity)]
  have hx₀ : x₀ = (2 + 2 * ((β₀ 1).weights 0 : ℝ)) / 3 := by
    have hγw i : ((γ₀ i).weights 0 : ℝ) = 2⁻¹ := by simp [γ₀]
    dsimp only [x₀]; rw [lossyOptMean_def, losslessOptMean_def, losslessCompCount_def,
      Fin.sum_univ_two, Fin.sum_univ_two]; simp_rw [losslessClassResp_lossyHatResp]
    simp only [losslessClassResp_def, y₀, μ_x₀, hγw, ↓reduceIte, one_ne_zero, mul_zero, zero_add]
    rw [show (2 * 2⁻¹ + ((β₀ 0).weights 0 : ℝ)) / 3 + (2 * 2⁻¹ + ((β₀ 1).weights 0 : ℝ)) / 3 = 1
      by linarith only [hβs], div_one]; ring
  have hx0gt : 0 < x₀ := by have := NNReal.coe_nonneg ((β₀ 1).weights 0); linarith only [hx₀, this]
  have hx0lt : x₀ < 1 := by
    have h1 : ((β₀ 1).weights 0 : ℝ) < 1 / 2 := by
      rw [hβ1, div_lt_div_iff₀ (by positivity) two_pos]
      linarith only [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
    linarith only [hx₀, h1]
  let Cst : ℝ := 1 - ((1 / 2 : ℝ) * log (π * exp 1) + log (2⁻¹ / Real.sqrt (2 * π)))
  have heval x : lossyDEst y₀ μ_x₀ v_x₀ γ₀ α₀ (μWith x) v₀ 1 = 4⁻¹ * (x ^ 2 + (x - 2) ^ 2) -
      2⁻¹ * log (exp (-x ^ 2 / 2) + exp (-2)) - 2⁻¹ * log (exp (-(x - 2) ^ 2 / 2) + 1) + Cst := by
    rw [lossyDEst_def, lossyDVar_def, lossyDProd_def]; simp_rw [Fin.sum_univ_two]
    have hkl (μ₁ μ₂ : Fin 1 → ℝ) :
        lossySingleKL μ₁ (fun _ ↦ 1) μ₂ (fun _ ↦ 1) 1 = (μ₁ 0 - μ₂ 0) ^ 2 := by
      rw [lossySingleKL_eq one_pos _ _ _ _ one_pos]; simp
    have hs0 : (2⁻¹ : ℝ) * lossySimpProdIntegral (μ_x₀ 0) (μWith x 0 0) + 2⁻¹ *
        lossySimpProdIntegral (μ_x₀ 0) (μWith x 0 1) = (2⁻¹ / Real.sqrt (2 * π)) *
          (exp (-x ^ 2 / 2) + exp (-2)) := by
      simp only [lossySimpProdIntegral_def, μ_x₀, μWith, Fin.sum_univ_one, ↓reduceIte,
        one_ne_zero, Nat.cast_one, Real.sqrt_one, pow_one, mul_one, zero_sub, even_two,
        Even.neg_pow, neg_div]; norm_num; ring
    have hs1 : (2⁻¹ : ℝ) * lossySimpProdIntegral (μ_x₀ 1) (μWith x 0 0) + 2⁻¹ *
        lossySimpProdIntegral (μ_x₀ 1) (μWith x 0 1) = (2⁻¹ / Real.sqrt (2 * π)) *
          (exp (-(x - 2) ^ 2 / 2) + 1) := by
      simp only [lossySimpProdIntegral_def, μ_x₀, μWith, Fin.sum_univ_one, one_ne_zero,
        ↓reduceIte, Nat.cast_one, Real.sqrt_one, pow_one, mul_one, sub_self, zero_pow two_ne_zero,
        zero_div, neg_zero, exp_zero, neg_div, show (2 - x) ^ 2 = (x - 2) ^ 2 by ring]; ring
    simp only [y₀, α₀, γ₀, v_x₀, v₀, uniformStdSimplex_weights, Fintype.card_fin,
      Nat.cast_ofNat, NNReal.coe_inv, NNReal.coe_ofNat, div_self (by norm_num : (2⁻¹ : ℝ) ≠ 0),
      log_one, sub_zero, Nat.cast_one, Real.sqrt_one, mul_one]
    rw [hkl, hkl, hkl, hkl, hs0, hs1,
      log_mul (by positivity : (2⁻¹ / Real.sqrt (2 * π) : ℝ) ≠ 0) (by positivity),
      log_mul (by positivity : (2⁻¹ / Real.sqrt (2 * π) : ℝ) ≠ 0) (by positivity)]
    simp only [μ_x₀, μWith, ↓reduceIte, one_ne_zero, zero_sub, even_two, Even.neg_pow, sub_self,
      zero_pow two_ne_zero, Cst]; ring
  let p0 : ℝ := exp (-x₀ ^ 2 / 2) / (exp (-x₀ ^ 2 / 2) + exp (-2))
  let p1 : ℝ := exp (-(x₀ - 2) ^ 2 / 2) / (exp (-(x₀ - 2) ^ 2 / 2) + 1)
  have hderiv : HasDerivAt (fun x : ℝ ↦ lossyDEst y₀ μ_x₀ v_x₀ γ₀ α₀ (μWith x) v₀ 1)
      (x₀ - 1 + 2⁻¹ * (p0 * x₀ + p1 * (x₀ - 2))) x₀ := by
    simp_rw [heval]
    have hx := hasDerivAt_id' x₀; have hxm2 := hx.sub_const 2
    have hd1 := ((hx.pow 2).add (hxm2.pow 2)).const_mul (4⁻¹ : ℝ)
    have hd2 := ((((hx.pow 2).neg.div_const 2).exp.add_const (exp (-2))).log
      (by positivity)).const_mul (2⁻¹ : ℝ)
    have hd3 := ((((hxm2.pow 2).neg.div_const 2).exp.add_const 1).log
      (by positivity)).const_mul (2⁻¹ : ℝ)
    convert ((hd1.sub hd2).sub hd3).add_const Cst using 1
    dsimp only [p0, p1]
    simp only [Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    rw [show (-x₀ ^ 2 / 2 : ℝ) = -(x₀ ^ 2) * (1 / 2) by ring,
      show (-(x₀ - 2) ^ 2 / 2 : ℝ) = -((-2 + x₀) ^ 2) * (1 / 2) by ring]; ring
  have hp0 : p0 < ((β₀ 0).weights 0 : ℝ) := by
    dsimp only [p0]; rw [hβ0, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hlt :=
      Real.exp_lt_one_iff.mpr (show -x₀ ^ 2 / 2 < 0 by nlinarith only [sq_pos_of_pos hx0gt])
    nlinarith only [hlt, exp_pos (-2 : ℝ)]
  have hp1 : ((β₀ 1).weights 0 : ℝ) < p1 := by
    dsimp only [p1]; rw [hβ1, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hgt := Real.exp_lt_exp.mpr
      (show (-2 : ℝ) < -(x₀ - 2) ^ 2 / 2 by nlinarith only [hx0gt, hx0lt])
    nlinarith only [hgt]
  have hd_neg : x₀ - 1 + 2⁻¹ * (p0 * x₀ + p1 * (x₀ - 2)) < 0 := by
    have h1 := mul_lt_mul_of_pos_right hp0 hx0gt
    have h2 := mul_lt_mul_of_neg_right hp1 (show x₀ - 2 < 0 by linarith only [hx0lt])
    have hcomb : x₀ - 1 + 2⁻¹ * (((β₀ 0).weights 0 : ℝ) * x₀ + ((β₀ 1).weights 0 : ℝ) * (x₀ - 2)) =
        0 := by rw [show ((β₀ 0).weights 0 : ℝ) * x₀ + ((β₀ 1).weights 0 : ℝ) * (x₀ - 2) =
      x₀ - 2 * ((β₀ 1).weights 0 : ℝ) by linear_combination x₀ * hβs, hx₀]; ring
    linarith only [h1, h2, hcomb]
  rw [hderiv.deriv]; exact ⟨hx₀, hd_neg, hd_neg.ne⟩

end LossyProdAndEM

/-! ### 4. App. C.3 Stochastic Mean/Variance Updates, `< -ε` Failure, and Positivity Repair -/

section LossyStochasticUpdates

/-- Averaged class responsibility count under `lossyTildeResp` stays strictly positive whenever
`0 < losslessCompCount y γ c m`. -/
theorem lossyClassCount_tilde_pos {b C M : ℕ} (y : Fin b → Fin C)
    (γ β : Fin b → StdSimplex ℝ≥0 (Fin M)) {c : Fin C} {m : Fin M}
    (hb : 0 < losslessCompCount y γ c m) :
    0 < losslessCompCount y (lossyTildeResp γ β) c m :=
  compCount_convex_pos y γ β (by norm_num) (by norm_num) hb

/-- Distributional properties for App. C.3 (`eq:updates_lossy_single_app`, `main.tex:857-861`)
lossy stochastic EM updates: convex mixture weight updates, exact Gaussian mean laws, strictly
positive failure probability for both `w j ≤ 0` and `w j + ε < 0` under raw Gaussian noise, and
probability-`1` positivity + finite KL under clamped variance updates. -/
theorem lossyEst_stochastic_updates_properties {b C M d : ℕ} [NeZero M] (hd : 0 < d)
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (γ β : Fin b → StdSimplex ℝ≥0 (Fin M)) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0)
    (hb : ∀ c m, 0 < losslessCompCount y γ c m) (η₁ η₂ : ℝ) {η₃ : ℝ} (hη₃₀ : 0 ≤ η₃)
    (hη₃₁ : η₃ ≤ 1) (ζ₁ : ℝ≥0) {ζ₂ v_min ε : ℝ≥0} (hζ₂ : ζ₂ ≠ 0) (hv_min : v_min ≠ 0)
    (hε : 0 < ε) (c : Fin C) (m : Fin M) :
    let tildeγ := lossyTildeResp γ β
    let htb : 0 < losslessClassCount y tildeγ c := (losslessClassCount_def y tildeγ c).symm ▸
      Finset.sum_pos (fun m' _ ↦ lossyClassCount_tilde_pos y γ β (hb c m')) Finset.univ_nonempty
    (0 < (simplexConvexUpdate (α c) (lossyOptWeights y γ β c htb) hη₃₀ hη₃₁).weights m ↔
      0 < (α c).weights m ∨ 0 < η₃) ∧
    (stochasticMeanUpdateLaw (μ c m) (lossyOptMean y μ_x γ β c m) η₁ ζ₁ =
      diagGaussianMeasure (vecConvexUpdate (μ c m) (lossyOptMean y μ_x γ β c m) η₁)
        (fun _ ↦ ζ₁)) ∧
    (∀ j, 0 < rawStochasticVarUpdateLaw (v c m) (lossyOptVar y v_x γ c m) η₂ ζ₂
      {w | w j ≤ 0}) ∧
    (∀ j, 0 < rawStochasticVarUpdateLaw (v c m) (lossyOptVar y v_x γ c m) η₂ ζ₂
      {w | w j + (ε : ℝ) < 0}) ∧
    (clampedStochasticVarUpdateLaw v_min (v c m) (lossyOptVar y v_x γ c m) η₂ ζ₂
      {v' | ∀ j, v_min ≤ v' j ∧ v' j ≠ 0} = 1) ∧
    (∀ i, ∀ᵐ v' ∂clampedStochasticVarUpdateLaw v_min (v c m) (lossyOptVar y v_x γ c m) η₂ ζ₂,
      klDiv (diagGaussianMeasure 0 (lossyVarAdd (v_x i) ε))
        (diagGaussianMeasure 0 (lossyVarAdd v' ε)) ≠ ∞) ∧
    (∀ i μ', ∀ᵐ v' ∂clampedStochasticVarUpdateLaw v_min (v c m) (lossyOptVar y v_x γ c m) η₂ ζ₂,
      (∀ j, v_min ≤ v' j ∧ v' j ≠ 0) ∧
      klDiv (lossyProdLaw (μ_x i) (v_x i) ε) (lossyProdLaw μ' v' ε) ≠ ∞) := by
  intro tildeγ htb
  have hsim :
      0 < (simplexConvexUpdate (α c) (lossyOptWeights y γ β c htb) hη₃₀ hη₃₁).weights m ↔
        0 < (α c).weights m ∨ 0 < η₃ := by
    have ha : 0 < ((lossyOptWeights y γ β c htb).weights m : ℝ) := by
      rw [weights_lossyOptWeights_coe_apply]
      exact div_pos (lossyClassCount_tilde_pos y γ β (hb c m)) htb
    rw [← NNReal.coe_pos, ← NNReal.coe_pos (r := (α c).weights m),
      weights_simplexConvexUpdate_coe_apply]
    rcases eq_or_lt_of_le hη₃₀ with rfl | hη3pos
    · simp
    · exact ⟨fun _ ↦ Or.inr hη3pos, fun _ ↦ add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hη₃₁) (NNReal.coe_nonneg _)) (mul_pos hη3pos ha)⟩
  have hae : ∀ᵐ v' ∂clampedStochasticVarUpdateLaw v_min (v c m) (lossyOptVar y v_x γ c m) η₂ ζ₂,
      ∀ j, v_min ≤ v' j ∧ v' j ≠ 0 :=
    (clampedStochasticVarUpdateLaw_ae_pos_and_klDiv_ne_top hv_min (fun _ ↦ 0) 0
      (fun _ ↦ one_ne_zero) (v c m) (lossyOptVar y v_x γ c m) η₂ ζ₂).1
  refine ⟨hsim, stochasticMeanUpdateLaw_eq_diagGaussianMeasure _ _ η₁ ζ₁,
    fun j ↦ rawStochasticVarUpdateLaw_nonpos_pos _ _ η₂ hζ₂ j,
    fun j ↦ rawStochasticVarUpdateLaw_lt_neg_pos _ _ η₂ hζ₂ j ε,
    clampedStochasticVarUpdateLaw_prob_pos hv_min _ _ η₂ ζ₂, fun i ↦ ?_, fun i μ' ↦ ?_⟩
  · filter_upwards [hae] with v' _
    exact klDiv_diagGaussianMeasure_ne_top 0 0 (lossyVarAdd_ne_zero (v_x i) hε)
      (lossyVarAdd_ne_zero v' hε)
  · filter_upwards [hae] with v' hv'
    exact ⟨hv', klDiv_lossyProdLaw_ne_top hd (μ_x i) (v_x i) μ' v' hε⟩

/-- Concrete `(b = 1, C = 1, M = 1, d = 1, ε = 1)` counterexample showing that the raw stochastic
variance update with Gaussian noise $\zeta_2 = 1$ in §4.2 and App. C.3 violates both $v' \le 0$
and $v' + \varepsilon < 0$ with strictly positive probability, while `clampedStochasticVarUpdateLaw`
maintains positivity (`1`), matches the unclamped update above `v_min`, and keeps KL divergences
finite almost surely. -/
theorem lossy_raw_var_update_lt_neg_eps_counterexample :
    let y₀ : Fin 1 → Fin 1 := fun _ ↦ 0; let μ_x₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    let v_x₀ : Fin 1 → Fin 1 → ℝ≥0 := fun _ _ ↦ 1
    let γ₀ : Fin 1 → StdSimplex ℝ≥0 (Fin 1) := fun _ ↦ uniformStdSimplex (Fin 1)
    let v₀ : Fin 1 → Fin 1 → Fin 1 → ℝ≥0 := fun _ _ _ ↦ 1
    0 < rawStochasticVarUpdateLaw (v₀ 0 0) (lossyOptVar y₀ v_x₀ γ₀ 0 0) (1 / 2) 1
      {w | w 0 ≤ 0} ∧
    0 < rawStochasticVarUpdateLaw (v₀ 0 0) (lossyOptVar y₀ v_x₀ γ₀ 0 0) (1 / 2) 1
      {w | w 0 + (1 : ℝ) < 0} ∧
    clampedStochasticVarUpdateLaw (1 / 10) (v₀ 0 0) (lossyOptVar y₀ v_x₀ γ₀ 0 0) (1 / 2) 1
      {v' | ∀ j, (1 / 10 : ℝ≥0) ≤ v' j ∧ v' j ≠ 0} = 1 ∧
    (∀ z, (∀ j, (1 / 10 : ℝ) ≤ vecConvexUpdate (fun k ↦ (v₀ 0 0 k : ℝ))
        (fun k ↦ (lossyOptVar y₀ v_x₀ γ₀ 0 0 k : ℝ)) (1 / 2) j + z j) →
      ∀ j, (clampedVarUpdate (1 / 10) (v₀ 0 0) (lossyOptVar y₀ v_x₀ γ₀ 0 0) (1 / 2) z j : ℝ) =
        vecConvexUpdate (fun k ↦ (v₀ 0 0 k : ℝ))
          (fun k ↦ (lossyOptVar y₀ v_x₀ γ₀ 0 0 k : ℝ)) (1 / 2) j + z j) ∧
    (∀ μ', ∀ᵐ v' ∂clampedStochasticVarUpdateLaw (1 / 10) (v₀ 0 0)
        (lossyOptVar y₀ v_x₀ γ₀ 0 0) (1 / 2) 1,
      klDiv (lossyProdLaw (μ_x₀ 0) (v_x₀ 0) 1) (lossyProdLaw μ' v' 1) ≠ ∞ ∧
      klDiv (diagGaussianMeasure (μ_x₀ 0) (v_x₀ 0)) (diagGaussianMeasure μ' v') ≠ ∞) := by
  intro y₀ μ_x₀ v_x₀ γ₀ v₀
  have hvmin : (1 / 10 : ℝ≥0) ≠ 0 := by norm_num
  refine ⟨rawStochasticVarUpdateLaw_nonpos_pos _ _ (1 / 2) one_ne_zero 0,
    rawStochasticVarUpdateLaw_lt_neg_pos _ _ (1 / 2) one_ne_zero 0 1,
    clampedStochasticVarUpdateLaw_prob_pos hvmin _ _ (1 / 2) 1,
    fun z hz j ↦ clampedVarUpdate_coe_eq_of_le hz j, fun μ' ↦ ?_⟩
  filter_upwards [(clampedStochasticVarUpdateLaw_ae_pos_and_klDiv_ne_top hvmin (μ_x₀ 0) μ'
    (fun _ ↦ one_ne_zero) (v₀ 0 0) (lossyOptVar y₀ v_x₀ γ₀ 0 0) (1 / 2) 1).2] with v' hkl
  exact ⟨klDiv_lossyProdLaw_ne_top one_pos (μ_x₀ 0) (v_x₀ 0) μ' v' one_pos, hkl⟩

end LossyStochasticUpdates

end Papers.arxiv_2502_15540
