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

public import Papers.arxiv_2502_15540.GaussianMixtureLossless
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Lossy Gaussian Mixture Regularizer and Weighted Self-Attention

Formalizes `arXiv:2502.15540v2` §4.2 and App. C.3 (part 1) under standard Lean axioms: (1) lossy
encoder decomposition $\hat{U}_1 + \hat{U}_2$, independent/coupled priors, E-step optimality, and
opposing-bound counterexamples; (2) repaired weighted self-attention and raw counterexample;
(3) §4.2 `lossyDVar` M-step global optimality (`lossyOptVar`) and stochastic parameter updates with
variance-positivity repair.

## Main declarations

* `Papers.arxiv_2502_15540.lossyMeanVar`, `lossyVarAdd`, `lossyEncoderMeasure`,
  `lossyMeanPrior`, `lossyVarPrior`, `lossyIndepPrior`, `lossyCoupledPrior`, `lossySingleKL`,
  `lossyKLUpper`, `lossyDVar`, `lossyEResp`, `lossyCollapsedVarReg`, `klDiv_lossyProdLaw_ne_top`,
  `klDiv_lossyIndepPrior_le_lossyKLUpper`, `klDiv_lossyCoupledPrior_le_lossyDVar`,
  `lossyIndepPrior_eq_var_counterexample`, `lossyCoupledPrior_eq_upper_counterexample`.
* `Papers.arxiv_2502_15540.lossyAttentionBeta`, `lossyEResp_eq_weighted_attention`,
  `lossy_raw_attention_counterexample`, `lossyOptVar`, `lossyOptVar_ne_zero`,
  `lossyDVar_mStep_optimality`, `lossyDVar_stochastic_updates_properties`.

## Source correspondence & errata

* `arXiv:2502.15540v2` §4.2, App. C.3.
* Errata: §4.2 omits factor $2$ and $+\varepsilon$ in weighted self-attention; App. C.3 splits
  `lossyIndepPrior` vs. `lossyCoupledPrior` (neither $D_{\mathrm{KL}}$ inequality reverses); raw
  stochastic Gaussian noise yields variance `≤ 0` (even `< -ε`) with strictly positive probability
  (repaired via `clampedStochasticVarUpdateLaw`).
-/

public section

namespace Papers.arxiv_2502_15540

open Convexity MeasureTheory ProbabilityTheory InformationTheory Real TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Perturbed Latent Decomposition and Independent vs. Coupled Lossy Priors -/

section LossyDecompositionAndPriors

/-- Dimension-scaled variance $\sqrt{d}/2$ for $\hat{U}_1$. -/
noncomputable def lossyMeanVar (d : ℕ) : ℝ≥0 := Real.toNNReal (Real.sqrt d / 2)
/-- Definitional unfolding of `lossyMeanVar`. -/
theorem lossyMeanVar_def (d : ℕ) : lossyMeanVar d = Real.toNNReal (Real.sqrt d / 2) := by rfl
/-- Real coercion of `lossyMeanVar`. -/
@[simp, grind =] theorem lossyMeanVar_coe (d : ℕ) : (lossyMeanVar d : ℝ) = Real.sqrt d / 2 :=
  Real.coe_toNNReal _ (by positivity)
/-- `lossyMeanVar d` is strictly positive whenever `0 < d`. -/
theorem lossyMeanVar_pos {d : ℕ} (hd : 0 < d) : 0 < lossyMeanVar d := by
  rw [← NNReal.coe_pos, lossyMeanVar_coe]; exact div_pos (Real.sqrt_pos.mpr (by positivity)) two_pos
/-- `lossyMeanVar d` is nonzero whenever `0 < d`. -/
theorem lossyMeanVar_ne_zero {d : ℕ} (hd : 0 < d) : lossyMeanVar d ≠ 0 := (lossyMeanVar_pos hd).ne'
/-- Variance-shifted coordinate vector $v + \varepsilon$ for $\hat{U}_2$. -/
def lossyVarAdd {d : ℕ} (v : Fin d → ℝ≥0) (ε : ℝ≥0) : Fin d → ℝ≥0 := fun j ↦ v j + ε
/-- Definitional unfolding of `lossyVarAdd`. -/
theorem lossyVarAdd_def {d : ℕ} (v : Fin d → ℝ≥0) (ε : ℝ≥0) :
    lossyVarAdd v ε = fun j ↦ v j + ε := by rfl
/-- Pointwise evaluation of `lossyVarAdd`. -/
@[simp, grind =] theorem lossyVarAdd_apply {d : ℕ} (v : Fin d → ℝ≥0) (ε : ℝ≥0) (j : Fin d) :
    lossyVarAdd v ε j = v j + ε := by rfl
/-- Every coordinate of `lossyVarAdd v ε` is nonzero when `0 < ε`. -/
theorem lossyVarAdd_ne_zero {d : ℕ} (v : Fin d → ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) (j : Fin d) :
    lossyVarAdd v ε j ≠ 0 := (lt_of_lt_of_le hε (le_add_self (a := ε) (b := v j))).ne'

/-- Convolution of two `d`-dimensional diagonal Gaussian measures adds means and variances. -/
theorem diagGaussianMeasure_conv {d : ℕ} (μ₁ μ₂ : Fin d → ℝ) (v₁ v₂ : Fin d → ℝ≥0) :
    (diagGaussianMeasure μ₁ v₁) ∗ (diagGaussianMeasure μ₂ v₂) =
      diagGaussianMeasure (μ₁ + μ₂) (v₁ + v₂) := by
  have hp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
    (fun j ↦ gaussianReal (μ₁ j) (v₁ j)) (fun j ↦ gaussianReal (μ₂ j) (v₂ j))
  rw [diagGaussianMeasure_def, diagGaussianMeasure_def, diagGaussianMeasure_def, Measure.conv,
    ← hp.map_eq, Measure.map_map measurable_add hp.measurable, Function.comp_def,
    show (fun z : Fin d → ℝ × ℝ ↦ (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d) z).1 +
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d) z).2) = fun z j ↦ (z j).1 + (z j).2
      from rfl, Measure.pi_map_pi (f := fun _ (z : ℝ × ℝ) ↦ z.1 + z.2)
      (fun _ ↦ measurable_add.aemeasurable)]
  exact congrArg Measure.pi (funext fun _ ↦ gaussianReal_conv_gaussianReal)

section
variable {d : ℕ} (μ_x : Fin d → ℝ) (v_x : Fin d → ℝ≥0) (ε : ℝ≥0)
/-- Perturbed encoder law
$\mathcal{N}(\mu_x, (\sqrt{d}/2)\mathrm{I}_d + \mathrm{diag}(v_x + \varepsilon))$. -/
noncomputable def lossyEncoderMeasure : Measure (Fin d → ℝ) :=
  diagGaussianMeasure μ_x (fun j ↦ lossyMeanVar d + lossyVarAdd v_x ε j)
/-- Definitional unfolding of `lossyEncoderMeasure`. -/
theorem lossyEncoderMeasure_def : lossyEncoderMeasure μ_x v_x ε =
    diagGaussianMeasure μ_x (fun j ↦ lossyMeanVar d + lossyVarAdd v_x ε j) := by rfl
/-- `lossyEncoderMeasure` is a probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureLossyEncoderMeasure :
    IsProbabilityMeasure (lossyEncoderMeasure μ_x v_x ε) := by
  rw [lossyEncoderMeasure_def]; infer_instance
/-- Convolution identity decomposing `lossyEncoderMeasure` as $\hat{U}_1 * \hat{U}_2$. -/
theorem lossyEncoderMeasure_eq_conv : lossyEncoderMeasure μ_x v_x ε =
    (diagGaussianMeasure μ_x (fun _ ↦ lossyMeanVar d)) ∗
      (diagGaussianMeasure 0 (lossyVarAdd v_x ε)) := by
  rw [lossyEncoderMeasure_def, diagGaussianMeasure_conv, add_zero]; rfl
/-- Pushforward-along-addition identity for `lossyEncoderMeasure` from independent product laws. -/
theorem lossyEncoderMeasure_eq_map_add : lossyEncoderMeasure μ_x v_x ε =
    ((diagGaussianMeasure μ_x (fun _ ↦ lossyMeanVar d)).prod
      (diagGaussianMeasure 0 (lossyVarAdd v_x ε))).map (fun p ↦ p.1 + p.2) :=
  lossyEncoderMeasure_eq_conv μ_x v_x ε
end

/-- Law of $U_1 + U_2$ for independent $\hat{U}_1, \hat{U}_2$ equals `lossyEncoderMeasure`. -/
theorem map_add_eq_lossyEncoderMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {μ_x : Fin d → ℝ} {v_x : Fin d → ℝ≥0} {ε : ℝ≥0} {U₁ U₂ : Ω → Fin d → ℝ}
    (hU : IndepFun U₁ U₂ P) (hU₁ : HasLaw U₁ (diagGaussianMeasure μ_x (fun _ ↦ lossyMeanVar d)) P)
    (hU₂ : HasLaw U₂ (diagGaussianMeasure 0 (lossyVarAdd v_x ε)) P) :
    P.map (U₁ + U₂) = lossyEncoderMeasure μ_x v_x ε := by
  have : SigmaFinite (P.map U₁) := by rw [hU₁.map_eq]; infer_instance
  have : SigmaFinite (P.map U₂) := by rw [hU₂.map_eq]; infer_instance
  rw [hU.map_add_eq_map_conv_map₀' hU₁.aemeasurable hU₂.aemeasurable, hU₁.map_eq, hU₂.map_eq,
    ← lossyEncoderMeasure_eq_conv] <;> assumption

section
variable {C M d : ℕ} (α : Fin C → StdSimplex ℝ≥0 (Fin M)) (μ : Fin C → Fin M → Fin d → ℝ)
  (v : Fin C → Fin M → Fin d → ℝ≥0) (ε : ℝ≥0) (c : Fin C)
/-- Marginal Gaussian mixture prior $Q_{c,1}$ for the mean component $\hat{U}_1$. -/
noncomputable def lossyMeanPrior : Measure (Fin d → ℝ) :=
  diagGaussianMixture (α c) (μ c) (fun _ _ ↦ lossyMeanVar d)
/-- Definitional unfolding of `lossyMeanPrior`. -/
theorem lossyMeanPrior_def : lossyMeanPrior α μ c =
    diagGaussianMixture (α c) (μ c) (fun _ _ ↦ lossyMeanVar d) := by rfl
/-- `lossyMeanPrior` is a probability measure. -/
instance instIsProbabilityMeasureLossyMeanPrior :
    IsProbabilityMeasure (lossyMeanPrior α μ c) := by rw [lossyMeanPrior_def]; infer_instance
/-- Marginal Gaussian mixture prior $Q_{c,2}$ for the centered variance component $\hat{U}_2$. -/
noncomputable def lossyVarPrior : Measure (Fin d → ℝ) :=
  diagGaussianMixture (α c) (fun _ _ ↦ 0) (fun m j ↦ lossyVarAdd (v c m) ε j)
/-- Definitional unfolding of `lossyVarPrior`. -/
theorem lossyVarPrior_def : lossyVarPrior α v ε c =
    diagGaussianMixture (α c) (fun _ _ ↦ 0) (fun m j ↦ lossyVarAdd (v c m) ε j) := by rfl
/-- `lossyVarPrior` is a probability measure. -/
instance instIsProbabilityMeasureLossyVarPrior :
    IsProbabilityMeasure (lossyVarPrior α v ε c) := by rw [lossyVarPrior_def]; infer_instance
/-- Independent convolution prior $Q_c^{\mathrm{ind}} = Q_{c,1} * Q_{c,2}$. -/
noncomputable def lossyIndepPrior : Measure (Fin d → ℝ) :=
  ((lossyMeanPrior α μ c).prod (lossyVarPrior α v ε c)).map (fun p ↦ p.1 + p.2)
/-- Definitional unfolding of `lossyIndepPrior`. -/
theorem lossyIndepPrior_def : lossyIndepPrior α μ v ε c =
    ((lossyMeanPrior α μ c).prod (lossyVarPrior α v ε c)).map (fun p ↦ p.1 + p.2) := by rfl
/-- Convolution characterization of `lossyIndepPrior`. -/
theorem lossyIndepPrior_eq_conv : lossyIndepPrior α μ v ε c =
    (lossyMeanPrior α μ c) ∗ (lossyVarPrior α v ε c) := by rfl
/-- `lossyIndepPrior` is a probability measure. -/
instance instIsProbabilityMeasureLossyIndepPrior :
    IsProbabilityMeasure (lossyIndepPrior α μ v ε c) := by
  rw [lossyIndepPrior_eq_conv]; infer_instance
/-- Coupled prior $Q_c^{\mathrm{coup}} = \sum_{m=1}^M \alpha_{c,m} (Q_{c,m,1} * Q_{c,m,2})$. -/
noncomputable def lossyCoupledPrior : Measure (Fin d → ℝ) :=
  diagGaussianMixture (α c) (μ c) (fun m j ↦ lossyMeanVar d + lossyVarAdd (v c m) ε j)
/-- Definitional unfolding of `lossyCoupledPrior`. -/
theorem lossyCoupledPrior_def : lossyCoupledPrior α μ v ε c = diagGaussianMixture (α c) (μ c)
    (fun m j ↦ lossyMeanVar d + lossyVarAdd (v c m) ε j) := by rfl
/-- `lossyCoupledPrior` is a probability measure. -/
instance instIsProbabilityMeasureLossyCoupledPrior :
    IsProbabilityMeasure (lossyCoupledPrior α μ v ε c) := by
  rw [lossyCoupledPrior_def]; infer_instance
/-- Each component of `lossyCoupledPrior` equals the convolution $Q_{c,m,1} * Q_{c,m,2}$. -/
theorem lossyCoupledPrior_component_eq_conv (m : Fin M) :
    diagGaussianMeasure (μ c m) (fun j ↦ lossyMeanVar d + lossyVarAdd (v c m) ε j) =
      (diagGaussianMeasure (μ c m) (fun _ ↦ lossyMeanVar d)) ∗
        (diagGaussianMeasure 0 (lossyVarAdd (v c m) ε)) := by
  rw [diagGaussianMeasure_conv, add_zero]; rfl
end

section
variable {d : ℕ} (μ_x : Fin d → ℝ) (v_x : Fin d → ℝ≥0) (μ_cm : Fin d → ℝ) (v_cm : Fin d → ℝ≥0)
  (ε : ℝ≥0)
/-- Componentwise lossy KL $D_{\mathrm{KL},\mathrm{lossy}}(P_{U|x,\hat{w}_e} \| Q_{c,m})$. -/
noncomputable def lossySingleKL : ℝ :=
  (klDiv (diagGaussianMeasure μ_x (fun _ ↦ lossyMeanVar d))
      (diagGaussianMeasure μ_cm (fun _ ↦ lossyMeanVar d))).toReal +
    (klDiv (diagGaussianMeasure 0 (lossyVarAdd v_x ε))
      (diagGaussianMeasure 0 (lossyVarAdd v_cm ε))).toReal
/-- Definitional unfolding of `lossySingleKL`. -/
theorem lossySingleKL_def : lossySingleKL μ_x v_x μ_cm v_cm ε =
    (klDiv (diagGaussianMeasure μ_x (fun _ ↦ lossyMeanVar d))
        (diagGaussianMeasure μ_cm (fun _ ↦ lossyMeanVar d))).toReal +
      (klDiv (diagGaussianMeasure 0 (lossyVarAdd v_x ε))
        (diagGaussianMeasure 0 (lossyVarAdd v_cm ε))).toReal := by rfl
/-- Nonnegativity of `lossySingleKL`. -/
theorem lossySingleKL_nonneg : 0 ≤ lossySingleKL μ_x v_x μ_cm v_cm ε :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
/-- Product-space encoder law on $(\hat{U}_1, \hat{U}_2)$. -/
noncomputable def lossyProdLaw : Measure ((Fin d → ℝ) × (Fin d → ℝ)) :=
  (diagGaussianMeasure μ_x (fun _ ↦ lossyMeanVar d)).prod
    (diagGaussianMeasure 0 (lossyVarAdd v_x ε))
/-- Definitional unfolding of `lossyProdLaw`. -/
theorem lossyProdLaw_def : lossyProdLaw μ_x v_x ε = (diagGaussianMeasure μ_x
    (fun _ ↦ lossyMeanVar d)).prod (diagGaussianMeasure 0 (lossyVarAdd v_x ε)) := by rfl
/-- `lossyProdLaw` is a probability measure. -/
instance instIsProbabilityMeasureLossyProdLaw :
    IsProbabilityMeasure (lossyProdLaw μ_x v_x ε) := by rw [lossyProdLaw_def]; infer_instance
end

/-- Exact closed form for `lossySingleKL` when `0 < d` and `0 < ε`. -/
theorem lossySingleKL_eq {d : ℕ} (hd : 0 < d) (μ_x : Fin d → ℝ) (v_x : Fin d → ℝ≥0)
    (μ_cm : Fin d → ℝ) (v_cm : Fin d → ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    lossySingleKL μ_x v_x μ_cm v_cm ε = (∑ j : Fin d, (μ_x j - μ_cm j) ^ 2) / Real.sqrt d +
      (1 / 2 : ℝ) * ∑ j : Fin d, (log (((v_cm j : ℝ) + ε) / ((v_x j : ℝ) + ε)) +
        ((v_x j : ℝ) + ε) / ((v_cm j : ℝ) + ε) - 1) := by
  have hm := fun _ : Fin d ↦ lossyMeanVar_ne_zero hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  rw [lossySingleKL_def, toReal_klDiv_diagGaussianMeasure _ _ hm hm,
    toReal_klDiv_diagGaussianMeasure _ _ (lossyVarAdd_ne_zero v_x hε) (lossyVarAdd_ne_zero v_cm hε)]
  refine congrArg₂ (· + ·) ?_ (by simp only [lossyVarAdd_apply, NNReal.coe_add, sub_self,
    zero_pow two_ne_zero, add_zero, one_div])
  simp_rw [(show ∀ j, log ((lossyMeanVar d : ℝ) / lossyMeanVar d) + ((lossyMeanVar d : ℝ) +
    (μ_x j - μ_cm j) ^ 2) / lossyMeanVar d - 1 = 2 * ((μ_x j - μ_cm j) ^ 2 / Real.sqrt d) from
    fun j ↦ by rw [lossyMeanVar_coe, div_self (div_pos hsd two_pos).ne', log_one, zero_add]
               field_simp [hsd.ne']; ring), ← Finset.mul_sum, ← Finset.sum_div]; ring

/-- Finiteness of the product-space KL divergence between two `lossyProdLaw` encoder/prior laws
when `0 < d` and `0 < ε`. -/
theorem klDiv_lossyProdLaw_ne_top {d : ℕ} (hd : 0 < d) (μ_x : Fin d → ℝ) (v_x : Fin d → ℝ≥0)
    (μ_cm : Fin d → ℝ) (v_cm : Fin d → ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    klDiv (lossyProdLaw μ_x v_x ε) (lossyProdLaw μ_cm v_cm ε) ≠ ∞ := by
  rw [lossyProdLaw_def, lossyProdLaw_def, TauCeti.klDiv_prod_prod]
  exact ENNReal.add_ne_top.mpr ⟨klDiv_diagGaussianMeasure_ne_top μ_x μ_cm
    (fun _ ↦ lossyMeanVar_ne_zero hd) (fun _ ↦ lossyMeanVar_ne_zero hd),
    klDiv_diagGaussianMeasure_ne_top 0 0 (lossyVarAdd_ne_zero v_x hε) (lossyVarAdd_ne_zero v_cm hε)⟩

private lemma toReal_klDiv_lossyProdLaw {d : ℕ} (hd : 0 < d) (μ_x : Fin d → ℝ) (v_x : Fin d → ℝ≥0)
    (μ_cm : Fin d → ℝ) (v_cm : Fin d → ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    (klDiv (lossyProdLaw μ_x v_x ε) (lossyProdLaw μ_cm v_cm ε)).toReal =
      lossySingleKL μ_x v_x μ_cm v_cm ε := by
  rw [lossyProdLaw_def, lossyProdLaw_def, TauCeti.klDiv_prod_prod, ENNReal.toReal_add
    (klDiv_diagGaussianMeasure_ne_top μ_x μ_cm (fun _ ↦ lossyMeanVar_ne_zero hd)
      (fun _ ↦ lossyMeanVar_ne_zero hd)) (klDiv_diagGaussianMeasure_ne_top 0 0
      (lossyVarAdd_ne_zero v_x hε) (lossyVarAdd_ne_zero v_cm hε)), lossySingleKL_def]

section
variable {C M d : ℕ} (μ_x : Fin d → ℝ) (v_x : Fin d → ℝ≥0) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
  (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) (ε : ℝ≥0) (c : Fin C)
/-- Split upper bound $D_{\mathrm{KL},\mathrm{upper}} =
D_{\mathrm{KL}}(\hat{U}_1 \| Q_{c,1}) + D_{\mathrm{KL}}(\hat{U}_2 \| Q_{c,2})$. -/
noncomputable def lossyKLUpper : ℝ :=
  (klDiv (diagGaussianMeasure μ_x (fun _ ↦ lossyMeanVar d)) (lossyMeanPrior α μ c)).toReal +
    (klDiv (diagGaussianMeasure 0 (lossyVarAdd v_x ε)) (lossyVarPrior α v ε c)).toReal
/-- Definitional unfolding of `lossyKLUpper`. -/
theorem lossyKLUpper_def : lossyKLUpper μ_x v_x α μ v ε c =
    (klDiv (diagGaussianMeasure μ_x (fun _ ↦ lossyMeanVar d)) (lossyMeanPrior α μ c)).toReal +
      (klDiv (diagGaussianMeasure 0 (lossyVarAdd v_x ε)) (lossyVarPrior α v ε c)).toReal := by rfl
/-- Extended-nonnegative split upper bound for `lossyIndepPrior` via data processing. -/
theorem klDiv_lossyIndepPrior_le_ennreal :
    klDiv (lossyEncoderMeasure μ_x v_x ε) (lossyIndepPrior α μ v ε c) ≤
      klDiv (diagGaussianMeasure μ_x (fun _ ↦ lossyMeanVar d)) (lossyMeanPrior α μ c) +
        klDiv (diagGaussianMeasure 0 (lossyVarAdd v_x ε)) (lossyVarPrior α v ε c) := by
  rw [lossyEncoderMeasure_eq_map_add, lossyIndepPrior_def, ← TauCeti.klDiv_prod_prod]
  exact klDiv_map_le _ _ measurable_add
end

/-- Real-valued split upper bound `klDiv(P_Uhat || lossyIndepPrior) ≤ lossyKLUpper`. -/
theorem klDiv_lossyIndepPrior_le_lossyKLUpper {C M d : ℕ} (hd : 0 < d) (μ_x : Fin d → ℝ)
    (v_x : Fin d → ℝ≥0) (α : Fin C → StdSimplex ℝ≥0 (Fin M)) (μ : Fin C → Fin M → Fin d → ℝ)
    (v : Fin C → Fin M → Fin d → ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) (c : Fin C) :
    (klDiv (lossyEncoderMeasure μ_x v_x ε) (lossyIndepPrior α μ v ε c)).toReal ≤
      lossyKLUpper μ_x v_x α μ v ε c := by
  have h1 := klDiv_diagGaussianMeasure_diagGaussianMixture_ne_top μ_x
    (fun _ ↦ lossyMeanVar_ne_zero hd) (α c) (μ c) (fun _ _ ↦ lossyMeanVar_ne_zero hd)
  have h2 := klDiv_diagGaussianMeasure_diagGaussianMixture_ne_top 0 (lossyVarAdd_ne_zero v_x hε)
    (α c) (fun _ _ ↦ 0) (fun m ↦ lossyVarAdd_ne_zero (v c m) hε)
  rw [lossyKLUpper_def, lossyMeanPrior_def, lossyVarPrior_def, ← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
    (klDiv_lossyIndepPrior_le_ennreal μ_x v_x α μ v ε c)

section
variable {b C M d : ℕ} (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
  (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
  (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) (ε : ℝ≥0)
/-- Lossy mini-batch variational KL upper bound
$D_{\mathrm{var}}(\gamma; \alpha, \mu, v, \varepsilon)$. -/
noncomputable def lossyDVar : ℝ := ∑ i : Fin b, ∑ m : Fin M, ((γ i).weights m : ℝ) *
  (lossySingleKL (μ_x i) (v_x i) (μ (y i) m) (v (y i) m) ε -
    log (((α (y i)).weights m : ℝ) / ((γ i).weights m : ℝ)))
/-- Definitional unfolding of `lossyDVar`. -/
theorem lossyDVar_def : lossyDVar y μ_x v_x γ α μ v ε = ∑ i : Fin b, ∑ m : Fin M,
    ((γ i).weights m : ℝ) * (lossySingleKL (μ_x i) (v_x i) (μ (y i) m) (v (y i) m) ε -
      log (((α (y i)).weights m : ℝ) / ((γ i).weights m : ℝ))) := by rfl
/-- Optimal E-step Gibbs responsibility simplex $\gamma_i^\star$ for the lossy regularizer. -/
noncomputable def lossyEResp (i : Fin b) : StdSimplex ℝ≥0 (Fin M) := klVariationalResp
  (lossyProdLaw (μ_x i) (v_x i) ε) (α (y i)) fun m ↦ lossyProdLaw (μ (y i) m) (v (y i) m) ε
/-- Definitional unfolding of `lossyEResp`. -/
theorem lossyEResp_def (i : Fin b) : lossyEResp y μ_x v_x α μ v ε i = klVariationalResp
    (lossyProdLaw (μ_x i) (v_x i) ε) (α (y i)) fun m ↦ lossyProdLaw (μ (y i) m) (v (y i) m) ε :=
  by rfl
/-- Collapsed LogSumExp lossy variational regularizer. -/
noncomputable def lossyCollapsedVarReg : ℝ := -∑ i : Fin b, log (∑ m : Fin M,
  ((α (y i)).weights m : ℝ) * exp (-lossySingleKL (μ_x i) (v_x i) (μ (y i) m) (v (y i) m) ε))
/-- Definitional unfolding of `lossyCollapsedVarReg`. -/
theorem lossyCollapsedVarReg_def : lossyCollapsedVarReg y μ_x v_x α μ v ε = -∑ i : Fin b,
    log (∑ m : Fin M, ((α (y i)).weights m : ℝ) *
      exp (-lossySingleKL (μ_x i) (v_x i) (μ (y i) m) (v (y i) m) ε)) := by rfl
end

/-- Closed-form Gibbs formula for `lossyEResp` when `0 < d` and `0 < ε`. -/
theorem weights_lossyEResp_coe_apply {b C M d : ℕ} (hd : 0 < d) (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε)
    (i : Fin b) (m : Fin M) : ((lossyEResp y μ_x v_x α μ v ε i).weights m : ℝ) =
      ((α (y i)).weights m : ℝ) * exp (-lossySingleKL (μ_x i) (v_x i) (μ (y i) m) (v (y i) m) ε) /
      ∑ m' : Fin M, ((α (y i)).weights m' : ℝ) *
        exp (-lossySingleKL (μ_x i) (v_x i) (μ (y i) m') (v (y i) m') ε) := by
  rw [lossyEResp_def, weights_klVariationalResp_coe_apply_of_ne_top
    (fun m' ↦ klDiv_lossyProdLaw_ne_top hd (μ_x i) (v_x i) (μ (y i) m') (v (y i) m') hε)]
  simp_rw [toReal_klDiv_lossyProdLaw hd (μ_x i) (v_x i) _ _ hε]

/-- E-step collapsed LogSumExp identity and unique minimization of `lossyDVar` at `lossyEResp`. -/
theorem lossyDVar_eStep_optimality {b C M d : ℕ} (hd : 0 < d) (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0) {γ : Fin b → StdSimplex ℝ≥0 (Fin M)}
    {α : Fin C → StdSimplex ℝ≥0 (Fin M)}
    (hsupp : ∀ i m, 0 < (γ i).weights m → 0 < (α (y i)).weights m)
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    (lossyDVar y μ_x v_x (lossyEResp y μ_x v_x α μ v ε) α μ v ε =
      lossyCollapsedVarReg y μ_x v_x α μ v ε) ∧
    (lossyDVar y μ_x v_x (lossyEResp y μ_x v_x α μ v ε) α μ v ε ≤ lossyDVar y μ_x v_x γ α μ v ε) ∧
    (lossyDVar y μ_x v_x γ α μ v ε = lossyDVar y μ_x v_x (lossyEResp y μ_x v_x α μ v ε) α μ v ε ↔
      γ = lossyEResp y μ_x v_x α μ v ε) := by
  have hfin i m := klDiv_lossyProdLaw_ne_top hd (μ_x i) (v_x i) (μ (y i) m) (v (y i) m) hε
  have htr i m := toReal_klDiv_lossyProdLaw hd (μ_x i) (v_x i) (μ (y i) m) (v (y i) m) hε
  have hcol : lossyDVar y μ_x v_x (lossyEResp y μ_x v_x α μ v ε) α μ v ε =
      lossyCollapsedVarReg y μ_x v_x α μ v ε := by
    rw [lossyDVar_def, lossyCollapsedVarReg_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (by
      rw [lossyEResp_def]
      simpa [htr i] using sum_mul_klVariationalResp_eq_neg_log_of_ne_top (hfin i))
  have hpt i : -log (∑ m : Fin M, ((α (y i)).weights m : ℝ) *
      exp (-lossySingleKL (μ_x i) (v_x i) (μ (y i) m) (v (y i) m) ε)) ≤
      ∑ m : Fin M, ((γ i).weights m : ℝ) * (lossySingleKL (μ_x i) (v_x i) (μ (y i) m)
        (v (y i) m) ε - log (((α (y i)).weights m : ℝ) / ((γ i).weights m : ℝ))) := by
    simpa [hfin i, htr i] using neg_log_sum_exp_le_variational_bound
      (fun m hm ↦ ⟨hsupp i m hm, hfin i m⟩)
  refine ⟨hcol, by rw [hcol, lossyCollapsedVarReg_def, ← Finset.sum_neg_distrib, lossyDVar_def]
                   exact Finset.sum_le_sum fun i _ ↦ hpt i,
    ⟨fun heq ↦ funext fun i ↦ ?_, fun h ↦ by rw [h]⟩⟩
  rw [hcol, lossyCollapsedVarReg_def, ← Finset.sum_neg_distrib, lossyDVar_def] at heq
  have hi := (Finset.sum_eq_sum_iff_of_le fun i' _ ↦ hpt i').mp heq.symm i (Finset.mem_univ i)
  rw [lossyEResp_def]
  exact (variational_bound_eq_neg_log_sum_exp_iff fun m hm ↦ ⟨hsupp i m hm, hfin i m⟩).mp
    (by simpa [hfin i, htr i] using hi.symm)

private lemma map_add_finiteMixtureMeasure {M d : ℕ} (α : StdSimplex ℝ≥0 (Fin M))
    (Q : Fin M → Measure ((Fin d → ℝ) × (Fin d → ℝ))) : (finiteMixtureMeasure α Q).map
      (fun p ↦ p.1 + p.2) = finiteMixtureMeasure α (fun m ↦ (Q m).map (fun p ↦ p.1 + p.2)) := by
  ext s hs; simp only [Measure.map_apply measurable_add hs, finiteMixtureMeasure_def,
    _root_.sum_apply, smul_apply, smul_eq_mul]

/-- For `lossyCoupledPrior`, the mini-batch KL regularizer is bounded above by `lossyDVar`. -/
theorem klDiv_lossyCoupledPrior_le_lossyDVar {b C M d : ℕ} (hd : 0 < d) (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0) {γ : Fin b → StdSimplex ℝ≥0 (Fin M)}
    {α : Fin C → StdSimplex ℝ≥0 (Fin M)}
    (hsupp : ∀ i m, 0 < (γ i).weights m → 0 < (α (y i)).weights m)
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∑ i : Fin b, (klDiv (lossyEncoderMeasure (μ_x i) (v_x i) ε)
        (lossyCoupledPrior α μ v ε (y i))).toReal ≤ lossyDVar y μ_x v_x γ α μ v ε := by
  rw [lossyDVar_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
  let P_i := lossyProdLaw (μ_x i) (v_x i) ε; let Q_i m := lossyProdLaw (μ (y i) m) (v (y i) m) ε
  have hs m hm : 0 < (α (y i)).weights m ∧ klDiv P_i (Q_i m) ≠ ∞ :=
    ⟨hsupp i m hm, klDiv_lossyProdLaw_ne_top hd _ _ _ _ hε⟩
  have hQ : (finiteMixtureMeasure (α (y i)) Q_i).map (fun p ↦ p.1 + p.2) =
      lossyCoupledPrior α μ v ε (y i) := by
    rw [map_add_finiteMixtureMeasure, lossyCoupledPrior_def, diagGaussianMixture_def]
    exact congrArg (finiteMixtureMeasure _)
      (funext fun m ↦ (lossyCoupledPrior_component_eq_conv μ v ε (y i) m).symm)
  have hdPI : (klDiv (lossyEncoderMeasure (μ_x i) (v_x i) ε)
      (lossyCoupledPrior α μ v ε (y i))).toReal ≤
      (klDiv P_i (finiteMixtureMeasure (α (y i)) Q_i)).toReal := by
    rw [lossyEncoderMeasure_eq_map_add (μ_x i) (v_x i) ε, ← hQ]
    exact ENNReal.toReal_mono (klDiv_finiteMixtureMeasure_ne_top P_i hs)
      (klDiv_map_le P_i _ measurable_add)
  have hvar := toReal_klDiv_finiteMixtureMeasure_le P_i (γ := γ i) (Q := Q_i) hs
  dsimp only [P_i, Q_i] at hvar
  simp_rw [toReal_klDiv_lossyProdLaw hd (μ_x i) (v_x i) _ _ hε] at hvar; exact hdPI.trans hvar

private lemma gaussianReal_Ioo_ge {R : ℝ} (hR : 0 < R) (v : ℝ≥0) :
    1 - (v : ℝ) / R ^ 2 ≤ (gaussianReal 0 v).real (Set.Ioo (-R) R) := by
  have hsub : (Set.Ioo (-R) R)ᶜ ⊆ {x : ℝ | R ≤ |x - 0|} := fun x hx ↦ by
    simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt, sub_zero] at hx ⊢
    by_cases h : -R < x <;> [exact (hx h).trans (le_abs_self x);
      exact (le_neg.mpr (not_lt.mp h)).trans (neg_le_abs x)]
  have hc := meas_ge_le_variance_div_sq (μ := gaussianReal 0 v) (memLp_id_gaussianReal 2) hR
  simp only [id_eq, integral_id_gaussianReal, variance_id_gaussianReal] at hc
  have hle := (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hc)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
  rw [← Measure.real_def, measureReal_compl measurableSet_Ioo, probReal_univ] at hle; linarith

private lemma gaussianReal_shifted_Ioo_real_le {m R : ℝ} (v : ℝ≥0) (hm : R < m) :
    (gaussianReal m v).real (Set.Ioo (-R) R) ≤ (v : ℝ) / (m - R) ^ 2 := by
  have hsub : Set.Ioo (-R) R ⊆ {x : ℝ | m - R ≤ |x - m|} := fun x hx ↦ by
    simp only [Set.mem_Ioo] at hx; exact le_trans (by linarith only [hx.2]) (neg_le_abs (x - m))
  have hc := meas_ge_le_variance_div_sq (μ := gaussianReal m v) (memLp_id_gaussianReal 2)
    (sub_pos.mpr hm)
  simp only [id_eq, integral_id_gaussianReal, variance_id_gaussianReal] at hc
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans hc)).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg v.coe_nonneg (sq_nonneg _)))

private lemma gaussianReal_centered_Ioo_real_le {R : ℝ} (hR : 0 ≤ R) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Set.Ioo (-R) R) ≤ 2 * R / Real.sqrt (2 * π * v) := by
  have hmono : ∫ x in Set.Ioo (-R) R, gaussianPDFReal 0 v x ≤
      ∫ _ in Set.Ioo (-R) R, (Real.sqrt (2 * π * v))⁻¹ :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun x _ ↦ by
        rw [gaussianPDFReal_def]; exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by positivity)))
  have hint : ∫ x in Set.Ioo (-R) R, gaussianPDFReal 0 v x ≤ 2 * R / Real.sqrt (2 * π * v) :=
    hmono.trans_eq (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith),
      sub_neg_eq_add, ← two_mul, div_eq_mul_inv])
  rw [Measure.real, gaussianReal_apply_eq_integral _ hv]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (ENNReal.ofReal_le_ofReal hint)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma fin1_diagGaussian_real (μ : Fin 1 → ℝ) (v : Fin 1 → ℝ≥0) {s : Set ℝ}
    (hs : MeasurableSet s) : (diagGaussianMeasure μ v).real {x : Fin 1 → ℝ | x 0 ∈ s} =
      (gaussianReal (μ 0) (v 0)).real s := by
  rw [show diagGaussianMeasure μ v = Measure.pi fun _ : Fin 1 ↦ gaussianReal (μ 0) (v 0) by
    rw [diagGaussianMeasure_def]; exact congrArg Measure.pi (funext fun j ↦ by fin_cases j; rfl),
    Measure.real, Measure.real]
  exact congrArg ENNReal.toReal ((measurePreserving_eval _ 0).measure_preimage hs.nullMeasurableSet)

private lemma fin1_diagGaussian_twoMixture_kl_ge {v_p : Fin 1 → ℝ≥0} (hv_p : ∀ j, v_p j ≠ 0)
    {μ_q : Fin 2 → Fin 1 → ℝ} {v_q : Fin 2 → Fin 1 → ℝ≥0} (hv_q : ∀ m j, v_q m j ≠ 0)
    {R p q : ℝ} (hR : 0 < R) (hp : p ≤ 1 - (v_p 0 : ℝ) / R ^ 2) (hpq : q ≤ p)
    (hq : 2⁻¹ * ((gaussianReal (μ_q 0 0) (v_q 0 0)).real (Set.Ioo (-R) R) +
      (gaussianReal (μ_q 1 0) (v_q 1 0)).real (Set.Ioo (-R) R)) ≤ q) :
    2 * (p - q) ^ 2 ≤ (klDiv (diagGaussianMeasure 0 v_p)
      (diagGaussianMixture (uniformStdSimplex (Fin 2)) μ_q v_q)).toReal := by
  let P := diagGaussianMeasure 0 v_p
  let Q := diagGaussianMixture (uniformStdSimplex (Fin 2)) μ_q v_q
  let E : Set (Fin 1 → ℝ) := {x | x 0 ∈ Set.Ioo (-R) R}
  have hP : p ≤ P.real E := by
    rw [fin1_diagGaussian_real _ _ measurableSet_Ioo]; exact hp.trans (gaussianReal_Ioo_ge hR _)
  have hQ : Q.real E ≤ q := by
    dsimp only [Q, E]; rw [Measure.real, diagGaussianMixture_def, finiteMixtureMeasure_def,
      _root_.sum_apply, Fin.sum_univ_two]
    simp only [uniformStdSimplex_weights, Fintype.card_fin, Nat.cast_ofNat,
      ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, smul_apply, smul_eq_mul, ← mul_add]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_add
      (measure_ne_top _ _) (measure_ne_top _ _), ← Measure.real_def, ← Measure.real_def,
      fin1_diagGaussian_real _ _ measurableSet_Ioo, fin1_diagGaussian_real _ _ measurableSet_Ioo]
    exact hq
  have hkl := (ENNReal.ofReal_le_iff_le_toReal
    (klDiv_diagGaussianMeasure_diagGaussianMixture_ne_top 0 hv_p _ μ_q hv_q)).mp
    ((ofReal_two_mul_sq_sub_le_binaryKL ⟨P.real E, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
      ⟨Q.real E, ⟨measureReal_nonneg, measureReal_le_one⟩⟩).trans
      (binaryKL_measureReal_le_klDiv P Q (s := E) ((measurable_pi_apply 0) measurableSet_Ioo)))
  have hsq : (p - q) ^ 2 ≤ (P.real E - Q.real E) ^ 2 := by nlinarith only [hP, hQ, hpq]
  linarith only [hkl, hsq]

private lemma log_two_lt_three_fourths : log 2 < 3 / 4 := by
  have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4; norm_num at hs
  have hp : (8 / 3 : ℝ) ^ 3 ≤ exp 3 :=
    (pow_le_pow_left₀ (by norm_num) hs 3).trans_eq (by rw [← exp_nat_mul, mul_one, Nat.cast_ofNat])
  have hlt := log_lt_log (by positivity) (by linarith only [hp] : (2 : ℝ) ^ 4 < exp 3)
  rw [log_pow, log_exp, Nat.cast_ofNat] at hlt; linarith only [hlt]

private lemma uniform_fin2_neg_log_le {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsFiniteMeasure P] (Q : Fin 2 → Measure α) (m₀ : Fin 2) (h : Q m₀ = P) :
    -log (∑ m : Fin 2, ((uniformStdSimplex (Fin 2)).weights m : ℝ) *
      exp (-(klDiv P (Q m)).toReal)) ≤ log 2 := by
  have hm₀ : (2⁻¹ : ℝ) = ((uniformStdSimplex (Fin 2)).weights m₀ : ℝ) *
      exp (-(klDiv P (Q m₀)).toReal) := by
    rw [h, klDiv_self]; simp [uniformStdSimplex_weights]
  have hs := Finset.single_le_sum (f := fun m : Fin 2 ↦
    ((uniformStdSimplex (Fin 2)).weights m : ℝ) * exp (-(klDiv P (Q m)).toReal))
    (fun m _ ↦ by positivity) (Finset.mem_univ m₀)
  rw [← hm₀] at hs; simpa [log_inv] using neg_le_neg (log_le_log (by norm_num) hs)

/-- Concrete `(b = 1, C = 1, M = 2, d = 1, ε = 1)` counterexample refuting
`lossyKLUpper ≤ lossyDVar` for `lossyIndepPrior`. -/
theorem lossyIndepPrior_eq_var_counterexample :
    ∃ (y : Fin 1 → Fin 1) (μ_x : Fin 1 → Fin 1 → ℝ) (v_x : Fin 1 → Fin 1 → ℝ≥0)
      (α : Fin 1 → StdSimplex ℝ≥0 (Fin 2)) (μ : Fin 1 → Fin 2 → Fin 1 → ℝ)
      (v : Fin 1 → Fin 2 → Fin 1 → ℝ≥0),
      (∀ i j, v_x i j ≠ 0) ∧ (∀ c m j, v c m j ≠ 0) ∧ (∀ c m, 0 < (α c).weights m) ∧
      lossyDVar y μ_x v_x (lossyEResp y μ_x v_x α μ v 1) α μ v 1 =
        lossyCollapsedVarReg y μ_x v_x α μ v 1 ∧
      lossyCollapsedVarReg y μ_x v_x α μ v 1 < log 2 ∧
      log 2 < lossyKLUpper (μ_x 0) (v_x 0) α μ v 1 (y 0) ∧
      lossyDVar y μ_x v_x (lossyEResp y μ_x v_x α μ v 1) α μ v 1 <
        lossyKLUpper (μ_x 0) (v_x 0) α μ v 1 (y 0) := by
  let y₀ : Fin 1 → Fin 1 := fun _ ↦ 0; let μ_x₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
  let v_x₀ : Fin 1 → Fin 1 → ℝ≥0 := fun _ _ ↦ 1
  let α₀ : Fin 1 → StdSimplex ℝ≥0 (Fin 2) := fun _ ↦ uniformStdSimplex (Fin 2)
  let μ₀ : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ m _ ↦ if m = 0 then 0 else 50
  let v₀ : Fin 1 → Fin 2 → Fin 1 → ℝ≥0 := fun _ m _ ↦ if m = 0 then 1 else 1000000
  have heq := (lossyDVar_eStep_optimality one_pos y₀ μ_x₀ v_x₀
    (γ := lossyEResp y₀ μ_x₀ v_x₀ α₀ μ₀ v₀ 1) (α := α₀) (fun _ _ _ ↦ by simp [α₀]) μ₀ v₀ one_pos).1
  have hcol_lt : lossyCollapsedVarReg y₀ μ_x₀ v_x₀ α₀ μ₀ v₀ 1 < log 2 := by
    rw [lossyCollapsedVarReg_def, Fin.sum_univ_one, Fin.sum_univ_two]
    have hgt : (2⁻¹ : ℝ) < ((α₀ 0).weights 0 : ℝ) * exp (-0) + ((α₀ 0).weights 1 : ℝ) *
        exp (-lossySingleKL (μ_x₀ 0) (v_x₀ 0) (μ₀ 0 1) (v₀ 0 1) 1) := by
      simp only [α₀, uniformStdSimplex_weights, Fintype.card_fin, Nat.cast_ofNat,
        NNReal.coe_inv, NNReal.coe_ofNat, neg_zero, exp_zero, mul_one]
      exact lt_add_of_pos_right _ (mul_pos (by norm_num) (exp_pos _))
    have hlog := log_lt_log (by norm_num) hgt; rw [log_inv] at hlog; dsimp only [y₀]
    rw [show lossySingleKL (μ_x₀ 0) (v_x₀ 0) (μ₀ 0 0) (v₀ 0 0) 1 = 0 by
      simp [lossySingleKL_def, μ_x₀, v_x₀, μ₀, v₀]]; linarith only [hlog]
  have hupp_gt : log 2 < lossyKLUpper (μ_x₀ 0) (v_x₀ 0) α₀ μ₀ v₀ 1 (y₀ 0) := by
    rw [lossyKLUpper_def, lossyMeanPrior_def, lossyVarPrior_def]
    have hs1 := gaussianReal_shifted_Ioo_real_le (lossyMeanVar 1) (m := 50) (R := 10) (by norm_num)
    simp only [lossyMeanVar_coe, Nat.cast_one, Real.sqrt_one] at hs1
    have hkl1 := fin1_diagGaussian_twoMixture_kl_ge (fun _ ↦ lossyMeanVar_ne_zero one_pos)
      (μ_q := μ₀ 0) (fun _ _ ↦ lossyMeanVar_ne_zero one_pos) (R := 10) (p := 199 / 200)
      (q := 101 / 200) (by norm_num) (by norm_num [lossyMeanVar_coe]) (by norm_num) (by
        have h0 := measureReal_le_one (μ := gaussianReal (μ₀ 0 0 0) (lossyMeanVar 1))
          (s := Set.Ioo (-10) 10)
        have h1 : (gaussianReal (μ₀ 0 1 0) (lossyMeanVar 1)).real (Set.Ioo (-10) 10) ≤ 1 / 3200 :=
          hs1.trans (by norm_num)
        linarith only [h0, h1])
    have hc2 := gaussianReal_centered_Ioo_real_le (by norm_num : (0 : ℝ) ≤ 20)
      (lossyVarAdd_ne_zero (v₀ 0 1) one_pos 0)
    simp only [lossyVarAdd_apply, NNReal.coe_add, NNReal.coe_one, v₀, one_ne_zero,
      ↓reduceIte] at hc2
    have hsq : (2000 : ℝ) < Real.sqrt (2 * π * (1000000 + 1)) :=
      Real.lt_sqrt_of_sq_lt (by linarith only [Real.two_le_pi])
    have hkl2 := fin1_diagGaussian_twoMixture_kl_ge (lossyVarAdd_ne_zero (v_x₀ 0) one_pos)
      (μ_q := fun _ _ ↦ 0) (v_q := fun m j ↦ lossyVarAdd (v₀ 0 m) 1 j)
      (fun m ↦ lossyVarAdd_ne_zero (v₀ 0 m) one_pos) (R := 20) (p := 199 / 200) (q := 51 / 100)
      (by norm_num) (by norm_num [v_x₀]) (by norm_num) (by
        have h0 := measureReal_le_one (μ := gaussianReal 0 (lossyVarAdd (v₀ 0 0) 1 0))
          (s := Set.Ioo (-20) 20)
        have h1 : (gaussianReal 0 (lossyVarAdd (v₀ 0 1) 1 0)).real (Set.Ioo (-20) 20) ≤ 1 / 50 :=
          hc2.trans ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq.le).trans_eq
            (by norm_num))
        linarith only [h0, h1])
    change log 2 <
      (klDiv (diagGaussianMeasure 0 _) (diagGaussianMixture (uniformStdSimplex _) _ _)).toReal +
      (klDiv (diagGaussianMeasure 0 _) (diagGaussianMixture (uniformStdSimplex _) _ _)).toReal
    linarith only [hkl1, hkl2, log_two_lt_three_fourths]
  exact ⟨y₀, μ_x₀, v_x₀, α₀, μ₀, v₀, fun _ _ ↦ one_ne_zero, fun _ m _ ↦ by
    fin_cases m <;> norm_num [v₀], fun _ _ ↦ by simp [α₀], heq, hcol_lt, hupp_gt,
    by rw [heq]; exact hcol_lt.trans hupp_gt⟩

/-- Concrete `(C = 1, M = 2, d = 1, ε = 1)` counterexample refuting
`klDiv(P_Uhat || lossyCoupledPrior) ≤ lossyKLUpper`. -/
theorem lossyCoupledPrior_eq_upper_counterexample :
    ∃ (μ_x : Fin 1 → ℝ) (v_x : Fin 1 → ℝ≥0) (α : Fin 1 → StdSimplex ℝ≥0 (Fin 2))
      (μ : Fin 1 → Fin 2 → Fin 1 → ℝ) (v : Fin 1 → Fin 2 → Fin 1 → ℝ≥0),
      (∀ j, v_x j ≠ 0) ∧ (∀ c m j, v c m j ≠ 0) ∧ (∀ c m, 0 < (α c).weights m) ∧
      lossyKLUpper μ_x v_x α μ v 1 0 <
        (klDiv (lossyEncoderMeasure μ_x v_x 1) (lossyCoupledPrior α μ v 1 0)).toReal := by
  let μ_x₀ : Fin 1 → ℝ := fun _ ↦ 0; let v_x₀ : Fin 1 → ℝ≥0 := fun _ ↦ 1
  let α₀ : Fin 1 → StdSimplex ℝ≥0 (Fin 2) := fun _ ↦ uniformStdSimplex (Fin 2)
  let μ₀ : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ m _ ↦ if m = 0 then 0 else 500
  let v₀ : Fin 1 → Fin 2 → Fin 1 → ℝ≥0 := fun _ m _ ↦ if m = 0 then 20000000 else 1
  refine ⟨μ_x₀, v_x₀, α₀, μ₀, v₀, fun _ ↦ one_ne_zero,
    fun _ m _ ↦ by fin_cases m <;> norm_num [v₀], fun _ _ ↦ by simp [α₀], ?_⟩
  have hupp : lossyKLUpper μ_x₀ v_x₀ α₀ μ₀ v₀ 1 0 ≤ 2 * log 2 := by
    rw [lossyKLUpper_def, lossyMeanPrior_def, lossyVarPrior_def, diagGaussianMixture_def,
      diagGaussianMixture_def]
    have h1 := (toReal_klDiv_finiteMixtureMeasure_le_neg_log (diagGaussianMeasure μ_x₀
        (fun _ ↦ lossyMeanVar 1)) (α₀ 0)
      (Q := fun m ↦ diagGaussianMeasure (μ₀ 0 m) (fun _ ↦ lossyMeanVar 1)) fun _ ↦
      klDiv_diagGaussianMeasure_ne_top _ _ (fun _ ↦ lossyMeanVar_ne_zero one_pos)
        (fun _ ↦ lossyMeanVar_ne_zero one_pos)).trans (uniform_fin2_neg_log_le _ _ 0 rfl)
    have h2 := (toReal_klDiv_finiteMixtureMeasure_le_neg_log (diagGaussianMeasure 0
        (lossyVarAdd v_x₀ 1)) (α₀ 0)
      (Q := fun m ↦ diagGaussianMeasure (fun _ ↦ 0) (fun j ↦ lossyVarAdd (v₀ 0 m) 1 j)) fun m ↦
      klDiv_diagGaussianMeasure_ne_top _ _ (lossyVarAdd_ne_zero v_x₀ one_pos)
        (lossyVarAdd_ne_zero (v₀ 0 m) one_pos)).trans (uniform_fin2_neg_log_le _ _ 1 rfl)
    exact (add_le_add h1 h2).trans_eq (two_mul _).symm
  have hv_ne (v : Fin 1 → ℝ≥0) j : lossyMeanVar 1 + lossyVarAdd v 1 j ≠ 0 :=
    ((lossyMeanVar_pos one_pos).trans_le le_self_add).ne'
  have hc0 := gaussianReal_centered_Ioo_real_le (by norm_num : (0 : ℝ) ≤ 50) (hv_ne (v₀ 0 0) 0)
  simp only [NNReal.coe_add, lossyMeanVar_coe, Nat.cast_one, Real.sqrt_one, lossyVarAdd_apply,
    NNReal.coe_one, v₀, ↓reduceIte] at hc0
  have hsq : (7000 : ℝ) < Real.sqrt (2 * π * (1 / 2 + (20000000 + 1))) :=
    Real.lt_sqrt_of_sq_lt (by linarith only [Real.two_le_pi])
  have hs1 := gaussianReal_shifted_Ioo_real_le (lossyMeanVar 1 + lossyVarAdd (v₀ 0 1) 1 0)
    (m := μ₀ 0 1 0) (R := 50) (by norm_num [μ₀])
  simp only [NNReal.coe_add, lossyMeanVar_coe, Nat.cast_one, Real.sqrt_one, lossyVarAdd_apply,
    NNReal.coe_one, v₀, μ₀, one_ne_zero, ↓reduceIte] at hs1
  have hkl := fin1_diagGaussian_twoMixture_kl_ge (hv_ne v_x₀) (μ_q := μ₀ 0)
    (v_q := fun m j ↦ lossyMeanVar 1 + lossyVarAdd (v₀ 0 m) 1 j) (fun m ↦ hv_ne (v₀ 0 m))
    (R := 50) (p := 999 / 1000) (q := 1 / 50) (by norm_num)
    (by norm_num [lossyMeanVar_coe, v_x₀]) (by norm_num) (by
      have h100 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2 * 50) (by positivity) hsq.le
      have h0 : (gaussianReal (μ₀ 0 0 0) (lossyMeanVar 1 + lossyVarAdd (v₀ 0 0) 1 0)).real
          (Set.Ioo (-50) 50) ≤ 1 / 50 := by
        norm_num at hc0 h100
        change (gaussianReal 0 (lossyMeanVar 1 + (20000000 + 1))).real (Set.Ioo (-50) 50) ≤ 1 / 50
        linarith only [hc0, h100]
      have h1 : (gaussianReal (μ₀ 0 1 0) (lossyMeanVar 1 + lossyVarAdd (v₀ 0 1) 1 0)).real
          (Set.Ioo (-50) 50) ≤ 1 / 50 := by
        change (gaussianReal 500 (lossyMeanVar 1 + (1 + 1))).real (Set.Ioo (-50) 50) ≤ 1 / 50
        linarith only [hs1]
      linarith only [h0, h1])
  rw [lossyEncoderMeasure_def, lossyCoupledPrior_def]
  change _ <
    (klDiv (diagGaussianMeasure 0 _) (diagGaussianMixture (uniformStdSimplex _) _ _)).toReal
  linarith only [hupp, hkl, log_two_lt_three_fourths]

end LossyDecompositionAndPriors

/-! ### 2. Repaired Weighted Self-Attention Identity and Raw Counterexample -/

section LossyWeightedSelfAttention

/-- Repaired weighted self-attention coefficient $\beta_{y_i, m}^{(t)}$ including $+\varepsilon$ and
the Gaussian log-ratio factor $1/2$. -/
noncomputable def lossyAttentionBeta {b C M d : ℕ} (y : Fin b → Fin C) (v_x : Fin b → Fin d → ℝ≥0)
    (α : Fin C → StdSimplex ℝ≥0 (Fin M)) (μ : Fin C → Fin M → Fin d → ℝ)
    (v : Fin C → Fin M → Fin d → ℝ≥0) (ε : ℝ≥0) (i : Fin b) (m : Fin M) : ℝ :=
  ((α (y i)).weights m : ℝ) * exp (-(∑ j : Fin d, (μ (y i) m j) ^ 2) / Real.sqrt d -
    (1 / 2 : ℝ) * ∑ j : Fin d, (log (((v (y i) m j : ℝ) + ε) / ((v_x i j : ℝ) + ε)) +
      ((v_x i j : ℝ) + ε) / ((v (y i) m j : ℝ) + ε)))
/-- Definitional unfolding of `lossyAttentionBeta`. -/
theorem lossyAttentionBeta_def {b C M d : ℕ} (y : Fin b → Fin C) (v_x : Fin b → Fin d → ℝ≥0)
    (α : Fin C → StdSimplex ℝ≥0 (Fin M)) (μ : Fin C → Fin M → Fin d → ℝ)
    (v : Fin C → Fin M → Fin d → ℝ≥0) (ε : ℝ≥0) (i : Fin b) (m : Fin M) :
    lossyAttentionBeta y v_x α μ v ε i m = ((α (y i)).weights m : ℝ) *
      exp (-(∑ j : Fin d, (μ (y i) m j) ^ 2) / Real.sqrt d - (1 / 2 : ℝ) * ∑ j : Fin d,
        (log (((v (y i) m j : ℝ) + ε) / ((v_x i j : ℝ) + ε)) +
          ((v_x i j : ℝ) + ε) / ((v (y i) m j : ℝ) + ε))) := by rfl

/-- Exact weighted self-attention softmax identity for `lossyEResp`. -/
theorem lossyEResp_eq_weighted_attention {b C M d : ℕ} (hd : 0 < d) (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε)
    (i : Fin b) (m : Fin M) : ((lossyEResp y μ_x v_x α μ v ε i).weights m : ℝ) =
      lossyAttentionBeta y v_x α μ v ε i m *
        exp (2 * (∑ j : Fin d, μ_x i j * μ (y i) m j) / Real.sqrt d) /
      ∑ m' : Fin M, lossyAttentionBeta y v_x α μ v ε i m' *
        exp (2 * (∑ j : Fin d, μ_x i j * μ (y i) m' j) / Real.sqrt d) := by
  let c : ℝ := exp (-(∑ j : Fin d, (μ_x i j) ^ 2) / Real.sqrt d + (d : ℝ) / 2)
  have hterm m' : ((α (y i)).weights m' : ℝ) *
      exp (-lossySingleKL (μ_x i) (v_x i) (μ (y i) m') (v (y i) m') ε) = c *
      (lossyAttentionBeta y v_x α μ v ε i m' *
        exp (2 * (∑ j : Fin d, μ_x i j * μ (y i) m' j) / Real.sqrt d)) := by
    rw [lossySingleKL_eq hd _ _ _ _ hε, lossyAttentionBeta_def]
    have hsq : ∑ j : Fin d, (μ_x i j - μ (y i) m' j) ^ 2 = (∑ j : Fin d, (μ_x i j) ^ 2) -
        2 * (∑ j : Fin d, μ_x i j * μ (y i) m' j) + ∑ j : Fin d, (μ (y i) m' j) ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
        ← Finset.mul_sum]
    have hsum1 : ∑ j : Fin d, (log (((v (y i) m' j : ℝ) + ε) / ((v_x i j : ℝ) + ε)) +
        ((v_x i j : ℝ) + ε) / ((v (y i) m' j : ℝ) + ε) - 1) = (∑ j : Fin d, (log (((v (y i) m' j :
        ℝ) + ε) / ((v_x i j : ℝ) + ε)) + ((v_x i j : ℝ) + ε) / ((v (y i) m' j : ℝ) + ε))) - d := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    dsimp only [c]; rw [hsq, hsum1, mul_left_comm (exp _), ← exp_add, mul_assoc _ (exp _),
      ← exp_add]; congr 2; ring
  rw [weights_lossyEResp_coe_apply hd _ _ _ _ _ _ hε]; simp_rw [hterm]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (exp_pos _).ne']

/-- Concrete `(b = 1, C = 1, M = 2, d = 1, ε = 1)` counterexample refuting the un-repaired
self-attention formula in `main.tex:358-360`. -/
theorem lossy_raw_attention_counterexample :
    let y₀ : Fin 1 → Fin 1 := fun _ ↦ 0; let μ_x₀ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let v_x₀ : Fin 1 → Fin 1 → ℝ≥0 := fun _ _ ↦ 1
    let α₀ : Fin 1 → StdSimplex ℝ≥0 (Fin 2) := fun _ ↦ uniformStdSimplex (Fin 2)
    let μ₀ : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ m _ ↦ if m = 0 then 0 else 1
    let v₀ : Fin 1 → Fin 2 → Fin 1 → ℝ≥0 := fun _ _ _ ↦ 1
    let rawBeta (m : Fin 2) : ℝ := ((α₀ (y₀ 0)).weights m : ℝ) *
      exp (-(∑ j : Fin 1, (μ₀ (y₀ 0) m j) ^ 2) / Real.sqrt 1) *
      exp (-∑ j : Fin 1, (log (Real.sqrt (v₀ (y₀ 0) m j) / Real.sqrt (v_x₀ 0 j)) +
        (v_x₀ 0 j : ℝ) / (2 * (v₀ (y₀ 0) m j : ℝ))))
    let rawGamma (m : Fin 2) : ℝ :=
      rawBeta m * exp ((∑ j : Fin 1, μ_x₀ 0 j * μ₀ (y₀ 0) m j) / Real.sqrt 1) /
      ∑ m' : Fin 2, rawBeta m' * exp ((∑ j : Fin 1, μ_x₀ 0 j * μ₀ (y₀ 0) m' j) / Real.sqrt 1)
    ((lossyEResp y₀ μ_x₀ v_x₀ α₀ μ₀ v₀ 1 0).weights 0 : ℝ) < rawGamma 0 ∧
      rawGamma 0 ≠ ((lossyEResp y₀ μ_x₀ v_x₀ α₀ μ₀ v₀ 1 0).weights 0 : ℝ) := by
  intro y₀ μ_x₀ v_x₀ α₀ μ₀ v₀ rawBeta rawGamma
  have hraw : rawGamma 0 = 1 / 2 := by
    have hb0 : rawBeta 0 = 2⁻¹ * exp (-2⁻¹) := by simp [rawBeta, α₀, y₀, μ₀, v₀, v_x₀]
    have hb1 : rawBeta 1 = 2⁻¹ * exp (-1) * exp (-2⁻¹) := by simp [rawBeta, α₀, y₀, μ₀, v₀, v_x₀]
    dsimp only [rawGamma]; rw [Fin.sum_univ_two, hb0, hb1]
    simp only [Fin.sum_univ_one, μ_x₀, μ₀, y₀, ↓reduceIte, Fin.isValue, mul_zero, exp_zero,
      mul_one, one_ne_zero, Real.sqrt_one, div_one]
    rw [show 2⁻¹ * exp (-1) * exp (-2⁻¹) * exp 1 = 2⁻¹ * exp (-2⁻¹) by
      rw [mul_right_comm _ (exp (-2⁻¹)) (exp 1), mul_assoc (2⁻¹ : ℝ), ← exp_add]; norm_num,
      ← two_mul]; field_simp [(exp_pos (-2⁻¹ : ℝ)).ne']
  have her : ((lossyEResp y₀ μ_x₀ v_x₀ α₀ μ₀ v₀ 1 0).weights 0 : ℝ) < 1 / 2 := by
    rw [weights_lossyEResp_coe_apply one_pos _ _ _ _ _ _ one_pos, Fin.sum_univ_two,
      show lossySingleKL (μ_x₀ 0) (v_x₀ 0) (μ₀ 0 0) (v₀ 0 0) 1 = 1 by
        rw [lossySingleKL_eq one_pos _ _ _ _ one_pos]; simp [μ_x₀, v_x₀, μ₀, v₀],
      show lossySingleKL (μ_x₀ 0) (v_x₀ 0) (μ₀ 0 1) (v₀ 0 1) 1 = 0 by
        rw [lossySingleKL_eq one_pos _ _ _ _ one_pos]; simp [μ_x₀, v_x₀, μ₀, v₀]]
    simp only [y₀, α₀, uniformStdSimplex_weights, Fintype.card_fin, Nat.cast_ofNat,
      NNReal.coe_inv, NNReal.coe_ofNat, neg_zero, exp_zero, mul_one]
    rw [div_lt_iff₀ (by positivity)]
    linarith only [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  exact ⟨hraw ▸ her, (hraw ▸ her).ne'⟩

end LossyWeightedSelfAttention

/-! ### 3. Lossy §4.2 M-Step Optimality and Stochastic Updates -/

section LossyDVarMStepAndUpdates

private lemma lossyClassResp_nonneg {b C M : ℕ} (y : Fin b → Fin C)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (i : Fin b) (c : Fin C) (m : Fin M) :
    0 ≤ losslessClassResp y γ i c m := by rw [losslessClassResp_def]; split_ifs <;> positivity

/-- Lossy M-step variance update ${v_{c,m,j}^*} = \frac{1}{b_{c,m}} \sum_{i=1}^b
\gamma_{i,c,m} v_{x_i, j}$, canceling the lossy shift $+\varepsilon$. -/
noncomputable def lossyOptVar {b C M d : ℕ} (y : Fin b → Fin C) (v_x : Fin b → Fin d → ℝ≥0)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (c : Fin C) (m : Fin M) (j : Fin d) : ℝ≥0 :=
  Real.toNNReal ((∑ i : Fin b, losslessClassResp y γ i c m * (v_x i j : ℝ)) /
    losslessCompCount y γ c m)

/-- Definitional unfolding of `lossyOptVar`. -/
theorem lossyOptVar_def {b C M d : ℕ} (y : Fin b → Fin C) (v_x : Fin b → Fin d → ℝ≥0)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (c : Fin C) (m : Fin M) (j : Fin d) :
    lossyOptVar y v_x γ c m j = Real.toNNReal
      ((∑ i : Fin b, losslessClassResp y γ i c m * (v_x i j : ℝ)) /
        losslessCompCount y γ c m) := by rfl

/-- Positivity of `lossyOptVar` when `v_x` is coordinatewise nonzero and `0 < b_{c,m}`. -/
theorem lossyOptVar_ne_zero {b C M d : ℕ} (y : Fin b → Fin C) {v_x : Fin b → Fin d → ℝ≥0}
    (hv_x : ∀ i j, v_x i j ≠ 0) (γ : Fin b → StdSimplex ℝ≥0 (Fin M))
    {c : Fin C} {m : Fin M} (hb : 0 < losslessCompCount y γ c m) (j : Fin d) :
    lossyOptVar y v_x γ c m j ≠ 0 := by
  have hex : ∃ i ∈ (Finset.univ : Finset (Fin b)), 0 < losslessClassResp y γ i c m := by
    by_contra! hle; exact hb.not_ge (by rw [losslessCompCount_def]; exact Finset.sum_nonpos hle)
  obtain ⟨i₀, hi₀, hpos₀⟩ := hex
  have hnum : 0 < ∑ i : Fin b, losslessClassResp y γ i c m * (v_x i j : ℝ) :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (lossyClassResp_nonneg y γ i c m) (NNReal.coe_nonneg _))
      ⟨i₀, hi₀, mul_pos hpos₀ (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hv_x i₀ j)))⟩
  rw [lossyOptVar_def]; exact (Real.toNNReal_pos.mpr (div_pos hnum hb)).ne'

private lemma log_eq_sub_one_iff_of_pos_lossy {r : ℝ} (hr : 0 < r) : log r = r - 1 ↔ r = 1 :=
  ⟨fun h ↦ by_contra fun hne ↦ by
    have := add_one_lt_exp (log_ne_zero_of_pos_of_ne_one hr hne); rw [exp_log hr] at this; linarith,
   fun h ↦ by subst h; simp⟩

private lemma lossyDVar_decomp {b C M d : ℕ} (hd : 0 < d) (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0) (γ : Fin b → StdSimplex ℝ≥0 (Fin M))
    {α : Fin C → StdSimplex ℝ≥0 (Fin M)} (hα : ∀ c m, 0 < (α c).weights m)
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0) {ε : ℝ≥0} (hε : 0 < ε) :
    lossyDVar y μ_x v_x γ α μ v ε =
      (∑ i : Fin b, ∑ m : Fin M, ((γ i).weights m : ℝ) *
          (log ((γ i).weights m : ℝ) + 2⁻¹ * ∑ j : Fin d, (-log ((v_x i j : ℝ) + ε) - 1))) +
        ∑ c : Fin C, (-∑ m : Fin M, losslessCompCount y γ c m * log ((α c).weights m : ℝ)) +
        (Real.sqrt d)⁻¹ * ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d, ∑ i : Fin b,
          losslessClassResp y γ i c m * (μ_x i j - μ c m j) ^ 2 +
        2⁻¹ * ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d,
          (losslessCompCount y γ c m * log ((v c m j : ℝ) + ε) +
            (∑ i : Fin b, losslessClassResp y γ i c m * ((v_x i j : ℝ) + ε)) /
              ((v c m j : ℝ) + ε)) := by
  have hε' : (0 : ℝ) < ε := hε
  let F i c m : ℝ := -log ((α c).weights m : ℝ) + ((∑ j : Fin d, (μ_x i j - μ c m j) ^ 2) /
    Real.sqrt d + 2⁻¹ * ∑ j : Fin d, (log ((v c m j : ℝ) + ε) + ((v_x i j : ℝ) + ε) /
    ((v c m j : ℝ) + ε)))
  let V c m j : ℝ := losslessCompCount y γ c m * log ((v c m j : ℝ) + ε) +
    (∑ i : Fin b, losslessClassResp y γ i c m * ((v_x i j : ℝ) + ε)) / ((v c m j : ℝ) + ε)
  rw [lossyDVar_def]
  have ht i m : ((γ i).weights m : ℝ) * (lossySingleKL (μ_x i) (v_x i) (μ (y i) m)
      (v (y i) m) ε - log (((α (y i)).weights m : ℝ) / ((γ i).weights m : ℝ))) =
      ((γ i).weights m : ℝ) * (log ((γ i).weights m : ℝ) + 2⁻¹ * ∑ j : Fin d,
        (-log ((v_x i j : ℝ) + ε) - 1)) + ((γ i).weights m : ℝ) * F i (y i) m := by
    have hld : ((γ i).weights m : ℝ) * log (((α (y i)).weights m : ℝ) / ((γ i).weights m : ℝ)) =
        ((γ i).weights m : ℝ) * log ((α (y i)).weights m : ℝ) -
          ((γ i).weights m : ℝ) * log ((γ i).weights m : ℝ) := by
      rcases eq_or_lt_of_le (NNReal.coe_nonneg ((γ i).weights m)) with h0 | hpos
      · simp [← h0]
      · rw [log_div (NNReal.coe_pos.mpr (hα (y i) m)).ne' hpos.ne', mul_sub]
    rw [lossySingleKL_eq hd _ _ _ _ hε, mul_sub, hld,
      show ∑ j : Fin d, (log (((v (y i) m j : ℝ) + ε) / ((v_x i j : ℝ) + ε)) +
        ((v_x i j : ℝ) + ε) / ((v (y i) m j : ℝ) + ε) - 1) = ∑ j : Fin d, ((-log ((v_x i j : ℝ) +
        ε) - 1) + (log ((v (y i) m j : ℝ) + ε) + ((v_x i j : ℝ) + ε) / ((v (y i) m j : ℝ) + ε)))
        from Finset.sum_congr rfl fun j _ ↦ (by rw [log_div (by positivity) (by positivity)]; ring),
      Finset.sum_add_distrib, one_div]; dsimp only [F]; ring
  have hswap : ∑ i : Fin b, ∑ m : Fin M, ((γ i).weights m : ℝ) * F i (y i) m =
      ∑ c : Fin C, ∑ m : Fin M, ∑ i : Fin b, losslessClassResp y γ i c m * F i c m := by
    symm; rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [losslessClassResp_def, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  have hs c m : ∑ i : Fin b, losslessClassResp y γ i c m * F i c m =
      -(losslessCompCount y γ c m * log ((α c).weights m : ℝ)) +
        ((Real.sqrt d)⁻¹ * ∑ j : Fin d, ∑ i : Fin b,
          losslessClassResp y γ i c m * (μ_x i j - μ c m j) ^ 2 + 2⁻¹ * ∑ j : Fin d, V c m j) := by
    dsimp only [F, V]; simp_rw [mul_add, Finset.sum_add_distrib, mul_neg,
      Finset.sum_neg_distrib, ← Finset.sum_mul, ← losslessCompCount_def]; congr 1
    refine congrArg₂ (· + ·)
      (by simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring) ?_
    simp_rw [mul_left_comm _ (2⁻¹ : ℝ), ← Finset.mul_sum]; congr 1
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg₂ (· + ·)
      (by rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (by rw [← Finset.sum_mul, ← losslessCompCount_def]))
      (by rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (by
            simp_rw [mul_div_assoc', ← Finset.sum_div, mul_add, Finset.sum_add_distrib,
              ← Finset.sum_mul, ← losslessCompCount_def]))
  simp_rw [ht]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [add_assoc]; congr 1
  rw [hswap]; simp_rw [hs]
  rw [Finset.sum_congr rfl fun c _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ ↦ by rw [Finset.sum_neg_distrib]) ?_
  rw [Finset.sum_congr rfl fun c _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_ <;> [simp_rw [← Finset.mul_sum];
    (dsimp only [V]; simp_rw [← Finset.mul_sum])]

/-- Closed-form M-step global optimality for §4.2 `lossyDVar`: `α* = losslessOptWeights`,
`μ* = losslessOptMean`, and `v* = lossyOptVar` (`σ_{c,m,j}^{*2} = b_{c,m}^{-1} ∑_i γ_{i,c,m}
σ_{x_i,j}^2`, canceling `ε`) uniquely minimize `lossyDVar` over all positive `α`, all `μ`, and all
`v : Fin C → Fin M → Fin d → ℝ≥0`. -/
theorem lossyDVar_mStep_optimality {b C M d : ℕ} [NeZero M] (hd : 0 < d)
    (y : Fin b → Fin C) (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (hb : ∀ c m, 0 < losslessCompCount y γ c m)
    {ε : ℝ≥0} (hε : 0 < ε) :
    let hbc (c : Fin C) : 0 < losslessClassCount y γ c :=
      (losslessClassCount_def y γ c).symm ▸ Finset.sum_pos (fun m _ ↦ hb c m) Finset.univ_nonempty
    let α_star (c : Fin C) := losslessOptWeights y γ c (hbc c)
    let μ_star := losslessOptMean y μ_x γ
    let v_star := lossyOptVar y v_x γ
    ∀ α μ v, (∀ c m, 0 < (α c).weights m) →
      lossyDVar y μ_x v_x γ α_star μ_star v_star ε ≤ lossyDVar y μ_x v_x γ α μ v ε ∧
      (lossyDVar y μ_x v_x γ α μ v ε = lossyDVar y μ_x v_x γ α_star μ_star v_star ε ↔
        α = α_star ∧ μ = μ_star ∧ v = v_star) := by
  intro hbc α_star μ_star v_star α μ v hα
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hαsp c m : 0 < (α_star c).weights m := by
    rw [← NNReal.coe_pos, weights_losslessOptWeights_coe_apply]; exact div_pos (hb c m) (hbc c)
  have hvsc c m j : (v_star c m j : ℝ) =
      (∑ i : Fin b, losslessClassResp y γ i c m * (v_x i j : ℝ)) / losslessCompCount y γ c m := by
    dsimp only [v_star]; rw [lossyOptVar_def, Real.coe_toNNReal _ (div_nonneg (Finset.sum_nonneg
      fun i _ ↦ mul_nonneg (lossyClassResp_nonneg y γ i c m) (NNReal.coe_nonneg _)) (hb c m).le)]
  rw [lossyDVar_decomp hd y μ_x v_x γ hα μ v hε,
    lossyDVar_decomp hd y μ_x v_x γ hαsp μ_star v_star hε]
  let wγ := losslessClassResp y γ; let bγ := losslessCompCount y γ
  let A (α' : Fin C → StdSimplex ℝ≥0 (Fin M)) :=
    ∑ c : Fin C, (-∑ m : Fin M, bγ c m * log ((α' c).weights m : ℝ))
  let M_obj (μ' : Fin C → Fin M → Fin d → ℝ) := (Real.sqrt d)⁻¹ * ∑ c : Fin C,
    ∑ m : Fin M, ∑ j : Fin d, ∑ i : Fin b, wγ i c m * (μ_x i j - μ' c m j) ^ 2
  let V_obj (v' : Fin C → Fin M → Fin d → ℝ≥0) := ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d,
    (bγ c m * log ((v' c m j : ℝ) + ε) +
      (∑ i : Fin b, wγ i c m * ((v_x i j : ℝ) + ε)) / ((v' c m j : ℝ) + ε))
  have hαm c := losslessOptWeights_min y γ c (hb c) (hα c)
  have hsumα : A α_star ≤ A α := Finset.sum_le_sum fun c _ ↦ (hαm c).1
  have hμd : ∑ c, ∑ m, ∑ j, ∑ i, wγ i c m * (μ_x i j - μ c m j) ^ 2 -
      ∑ c, ∑ m, ∑ j, ∑ i, wγ i c m * (μ_x i j - μ_star c m j) ^ 2 =
      ∑ c, ∑ m, ∑ j, bγ c m * (μ c m j - μ_star c m j) ^ 2 := by
    simp_rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    set μs := (∑ i' : Fin b, wγ i' c m * μ_x i' j) / bγ c m
    have hms : μ_star c m j = μs := losslessOptMean_def y μ_x γ c m j
    have hw_sum : ∑ i : Fin b, wγ i c m = bγ c m := (losslessCompCount_def y γ c m).symm
    have hpt i : wγ i c m * (μ_x i j - μ c m j) ^ 2 - wγ i c m * (μ_x i j - μs) ^ 2 =
        2 * (μs - μ c m j) * (wγ i c m * μ_x i j - wγ i c m * μs) +
          wγ i c m * (μ c m j - μs) ^ 2 := by ring
    simp_rw [hms, hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hw_sum, show ∑ i : Fin b, wγ i c m * μ_x i j -
        bγ c m * μs = 0 by dsimp [μs]; rw [mul_div_cancel₀ _ (hb c m).ne', sub_self],
      mul_zero, zero_add]
  have hμnn c m j : 0 ≤ bγ c m * (μ c m j - μ_star c m j) ^ 2 :=
    mul_nonneg (hb c m).le (sq_nonneg _)
  have hμsum_nn :
      0 ≤ ∑ c : Fin C, ∑ m : Fin M, ∑ j : Fin d, bγ c m * (μ c m j - μ_star c m j) ^ 2 :=
    Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun j _ ↦ hμnn c m j
  have hμle : M_obj μ_star ≤ M_obj μ :=
    mul_le_mul_of_nonneg_left (by linarith only [hμd, hμsum_nn]) (inv_nonneg.mpr hsd.le)
  have hs_div c m j : (∑ i : Fin b, wγ i c m * ((v_x i j : ℝ) + ε)) / bγ c m =
      (v_star c m j : ℝ) + ε := by
    simp only [wγ, bγ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← losslessCompCount_def]
    rw [add_div, mul_div_cancel_left₀ _ (hb c m).ne', hvsc c m j]
  have hv_pt c m j :
      (bγ c m * log ((v_star c m j : ℝ) + ε) +
        (∑ i : Fin b, wγ i c m * ((v_x i j : ℝ) + ε)) / ((v_star c m j : ℝ) + ε) ≤
        bγ c m * log ((v c m j : ℝ) + ε) +
        (∑ i : Fin b, wγ i c m * ((v_x i j : ℝ) + ε)) / ((v c m j : ℝ) + ε)) ∧
      (bγ c m * log ((v c m j : ℝ) + ε) +
        (∑ i : Fin b, wγ i c m * ((v_x i j : ℝ) + ε)) / ((v c m j : ℝ) + ε) =
        bγ c m * log ((v_star c m j : ℝ) + ε) +
        (∑ i : Fin b, wγ i c m * ((v_x i j : ℝ) + ε)) / ((v_star c m j : ℝ) + ε) ↔
        (v c m j : ℝ) + ε = (v_star c m j : ℝ) + ε) := by
    set s := ∑ i : Fin b, wγ i c m * ((v_x i j : ℝ) + ε)
    set vs := (v_star c m j : ℝ) + ε; set vv := (v c m j : ℝ) + ε
    have hvs : 0 < vs := add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) hε
    have hvv : 0 < vv := add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) hε
    have hr : 0 < vs / vv := div_pos hvs hvv
    have hs_eq : s = bγ c m * vs := by
      dsimp only [s, vs]; rw [← hs_div c m j, mul_div_cancel₀ _ (hb c m).ne']
    have hdiff : (bγ c m * log vv + s / vv) - (bγ c m * log vs + s / vs) =
        bγ c m * (vs / vv - 1 - log (vs / vv)) := by
      rw [hs_eq, mul_div_cancel_right₀ _ hvs.ne', mul_div_assoc, log_div hvs.ne' hvv.ne']; ring
    refine ⟨by linarith only [hdiff,
        mul_nonneg (hb c m).le (sub_nonneg.mpr (log_le_sub_one_of_pos hr))],
      ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
    have h0 := (mul_eq_zero.mp (by linarith only [hdiff, heq] :
      bγ c m * (vs / vv - 1 - log (vs / vv)) = 0)).resolve_left (hb c m).ne'
    exact ((div_eq_one_iff_eq hvv.ne').mp
      ((log_eq_sub_one_iff_of_pos_lossy hr).mp (by linarith))).symm
  have hsumv : V_obj v_star ≤ V_obj v := Finset.sum_le_sum fun c _ ↦
    Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun j _ ↦ (hv_pt c m j).1
  change _ + A α_star + M_obj μ_star + 2⁻¹ * V_obj v_star ≤ _ + A α + M_obj μ + 2⁻¹ * V_obj v ∧
    (_ + A α + M_obj μ + 2⁻¹ * V_obj v = _ + A α_star + M_obj μ_star + 2⁻¹ * V_obj v_star ↔ _)
  refine ⟨by linarith only [hsumα, hμle, hsumv],
    ⟨fun heq ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ by subst h1; subst h2; subst h3; rfl⟩⟩
  have heqα : A α = A α_star := by linarith only [heq, hsumα, hμle, hsumv]
  have heqμ : M_obj μ = M_obj μ_star := by linarith only [heq, hsumα, hμle, hsumv]
  have heqv : V_obj v = V_obj v_star := by linarith only [heq, hsumα, hμle, hsumv]
  have hα_eq : α = α_star := funext fun c ↦ (hαm c).2.mp
    ((Finset.sum_eq_sum_iff_of_le fun c' _ ↦ (hαm c').1).mp heqα.symm c (Finset.mem_univ c)).symm
  have hμ0 : ∑ c, ∑ m, ∑ j, bγ c m * (μ c m j - μ_star c m j) ^ 2 = 0 :=
    mul_left_cancel₀ (inv_pos.mpr hsd).ne' (by
      have hm : (Real.sqrt d)⁻¹ * ∑ c, ∑ m, ∑ j, bγ c m * (μ c m j - μ_star c m j) ^ 2 =
          M_obj μ - M_obj μ_star := by dsimp [M_obj]; rw [← hμd]; ring
      linarith only [heqμ, hm])
  have hc0 := (Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦ Finset.sum_nonneg fun m' _ ↦
    Finset.sum_nonneg fun j' _ ↦ hμnn c' m' j').mp hμ0
  have hμ_eq : μ = μ_star := funext fun c ↦ funext fun m ↦ funext fun j ↦ by
    have hm0 := (Finset.sum_eq_zero_iff_of_nonneg fun m' _ ↦ Finset.sum_nonneg fun j' _ ↦
      hμnn c m' j').mp (hc0 c (Finset.mem_univ c)) m (Finset.mem_univ m)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hμnn c m j').mp hm0 j
      (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hj0).resolve_left (hb c m).ne'))
  have hvc := (Finset.sum_eq_sum_iff_of_le fun c' _ ↦ Finset.sum_le_sum fun m' _ ↦
    Finset.sum_le_sum fun j' _ ↦ (hv_pt c' m' j').1).mp heqv.symm
  refine ⟨hα_eq, hμ_eq, funext fun c ↦ funext fun m ↦ funext fun j ↦ NNReal.eq ?_⟩
  have hvm := (Finset.sum_eq_sum_iff_of_le fun m' _ ↦ Finset.sum_le_sum fun j' _ ↦
    (hv_pt c m' j').1).mp (hvc c (Finset.mem_univ c)) m (Finset.mem_univ m)
  have hvj := (Finset.sum_eq_sum_iff_of_le fun j' _ ↦ (hv_pt c m j').1).mp hvm j
    (Finset.mem_univ j)
  exact add_right_cancel ((hv_pt c m j).2.mp hvj.symm)

/-- Distributional properties for §4.2 stochastic EM updates (`main.tex:356`): convex mixture weight
updates, exact Gaussian mean laws, strictly positive failure probability for `w j ≤ 0` and
`w j + ε < 0` under raw Gaussian noise, and probability-`1` positivity + finite KL under clamped
variance updates. -/
theorem lossyDVar_stochastic_updates_properties {b C M d : ℕ} [NeZero M] (y : Fin b → Fin C)
    (μ_x : Fin b → Fin d → ℝ) (v_x : Fin b → Fin d → ℝ≥0)
    (γ : Fin b → StdSimplex ℝ≥0 (Fin M)) (α : Fin C → StdSimplex ℝ≥0 (Fin M))
    (μ : Fin C → Fin M → Fin d → ℝ) (v : Fin C → Fin M → Fin d → ℝ≥0)
    (hb : ∀ c m, 0 < losslessCompCount y γ c m) (η₁ η₂ : ℝ) {η₃ : ℝ} (hη₃₀ : 0 ≤ η₃)
    (hη₃₁ : η₃ ≤ 1) (ζ₁ : ℝ≥0) {ζ₂ v_min ε : ℝ≥0} (hζ₂ : ζ₂ ≠ 0) (hv_min : v_min ≠ 0)
    (hε : 0 < ε) (c : Fin C) (m : Fin M) :
    let hbc : 0 < losslessClassCount y γ c := (losslessClassCount_def y γ c).symm ▸
      Finset.sum_pos (fun m' _ ↦ hb c m') Finset.univ_nonempty
    (0 < (simplexConvexUpdate (α c) (losslessOptWeights y γ c hbc) hη₃₀ hη₃₁).weights m ↔
      0 < (α c).weights m ∨ 0 < η₃) ∧
    (stochasticMeanUpdateLaw (μ c m) (losslessOptMean y μ_x γ c m) η₁ ζ₁ =
      diagGaussianMeasure (vecConvexUpdate (μ c m) (losslessOptMean y μ_x γ c m) η₁)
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
    (0 < d → ∀ i μ', ∀ᵐ v' ∂clampedStochasticVarUpdateLaw v_min (v c m)
        (lossyOptVar y v_x γ c m) η₂ ζ₂,
      (∀ j, v_min ≤ v' j ∧ v' j ≠ 0) ∧
      klDiv (lossyProdLaw (μ_x i) (v_x i) ε) (lossyProdLaw μ' v' ε) ≠ ∞) := by
  intro hbc
  have hsim :
      0 < (simplexConvexUpdate (α c) (losslessOptWeights y γ c hbc) hη₃₀ hη₃₁).weights m ↔
        0 < (α c).weights m ∨ 0 < η₃ := by
    have ha : 0 < ((losslessOptWeights y γ c hbc).weights m : ℝ) := by
      rw [weights_losslessOptWeights_coe_apply]; exact div_pos (hb c m) hbc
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
    clampedStochasticVarUpdateLaw_prob_pos hv_min _ _ η₂ ζ₂, fun i ↦ ?_, fun hd i μ' ↦ ?_⟩
  · filter_upwards [hae] with v' _
    exact klDiv_diagGaussianMeasure_ne_top 0 0 (lossyVarAdd_ne_zero (v_x i) hε)
      (lossyVarAdd_ne_zero v' hε)
  · filter_upwards [hae] with v' hv'
    exact ⟨hv', klDiv_lossyProdLaw_ne_top hd (μ_x i) (v_x i) μ' v' hε⟩

end LossyDVarMStepAndUpdates

end Papers.arxiv_2502_15540
