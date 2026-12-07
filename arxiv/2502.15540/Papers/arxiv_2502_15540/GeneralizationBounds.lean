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

public import Papers.arxiv_2502_15540.EntropyBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# In-Expectation and Tail Generalization Bounds for Representation Learning

This module formalizes the main lossless generalization guarantees for stochastic encoder-decoder
representation learning architectures under symmetric data-dependent latent priors, together with
realizable and unrealizable corollaries, expected risk moment bounds, and the expected empirical
label $\ell_1$ discrepancy bound under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_15540.empLabelDiffResidual`, `generalization_exp_hD_ennreal`,
  `generalization_exp_hD`, `generalization_exp_hD_ennreal_of_ten_le`,
  `generalization_exp_hD_of_ten_le`: expected empirical label-shift residual and in-expectation
  $h_D$ generalization bounds in extended-nonnegative and real forms.
* `Papers.arxiv_2502_15540.hD_expected_risks_le_integral_predLawP1`,
  `integral_genError_eq_sub`, `integral_popRisk_mem_Icc`, `integral_empRisk_mem_Icc`,
  `expected_genError_le_integral_hD_of_realizable`, `expected_genError_le_of_realizable`,
  `sq_expected_genError_le_integral_hD`, `sq_expected_genError_le`,
  `integral_empLabelL1Dist_le`: Jensen bridge from `predLawP1` to expected risks, realizable and
  unrealizable expected generalization corollaries, and the $\sqrt{2 C / n}$ expected empirical
  label $\ell_1$ bound.
* `Papers.arxiv_2502_15540.condLabelShift`, `generalization_tail_hD_ennreal`,
  `generalization_tail_hD`, `generalization_tail_hD_ennreal_of_ten_le`,
  `generalization_tail_hD_of_ten_le`: conditional label-shift penalty and high-probability tail
  bounds over $(S, S', W)$.

## Source correspondence

* `arXiv:2502.15540v2`, Section 3.1, Theorem 1, and Appendix G.1:
  in-expectation bound, realizable/unrealizable corollaries, and $O(\sqrt{C / n})$ label
  discrepancy bound.
* `arXiv:2502.15540v2`, Section 3.2, Theorem 2, and Appendix G.2:
  high-probability tail generalization bound.

## Formalization Notes

* In Theorem 1 and Theorem 2, $h_b$ and $h_D$ are defined in
  base-$2$ bits ($h_D \in [0, 2]$), whereas $D_{\mathrm{KL}}$ and $\ln$ in Donsker-Varadhan and
  the Bernoulli MGF bound $\mathbb{E}[\exp((n \ln 2 / 2) h_D)] \le n$
  are in nats. Applying Donsker-Varadhan to $\frac{n \ln 2}{2} f$ therefore yields the
  base-conversion factor $2 / \ln 2$ multiplying $(\mathrm{MDL}(\mathbf{Q}) + \ln n) / n$ and
  $(D_{\mathrm{KL}} + \ln(n / \delta)) / n$. Genuine continuous-feature counterexamples at
  $n = 10$ refuting the unscaled inequalities are proved in
  `LossyGeneralizationBounds.lean`.
-/

public section

namespace Papers.arxiv_2502_15540

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-! ### 1. In-Expectation Generalization Bound -/

section InExpectationBound

variable {X U We Wd : Type*} [MeasurableSpace X] [MeasurableSpace U]
  [MeasurableSpace We] [MeasurableSpace Wd] {C n : ℕ}

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

private theorem measurable_predLaw_hD :
    Measurable (fun q :
        ((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) × (Fin (2 * n) → Fin C) ↦
      hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
        (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))) :=
  (Measurable.of_discrete (f := fun r :
      (Fin n → Fin C) × (Fin n → Fin C) × (Fin (2 * n) → Fin C) ↦
    hD (empZeroOneLoss r.2.1 (secondHalf2n r.2.2)) (empZeroOneLoss r.1 (firstHalf2n r.2.2)))).comp
    (by fun_prop : Measurable fun q :
      ((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) × (Fin (2 * n) → Fin C) ↦
      (datasetLabels q.1.1, datasetLabels q.1.2.1, q.2))

private theorem measurable_predLaw_hLabelShift :
    Measurable (fun q :
        ((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) × (Fin (2 * n) → Fin C) ↦
      hLabelShift (datasetLabels q.1.1) (datasetLabels q.1.2.1)
        (firstHalf2n q.2) (secondHalf2n q.2)
        ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels q.1.1) (datasetLabels q.1.2.1))) :=
  (Measurable.of_discrete (f := fun r :
      (Fin n → Fin C) × (Fin n → Fin C) × (Fin (2 * n) → Fin C) ↦
    hLabelShift r.1 r.2.1 (firstHalf2n r.2.2) (secondHalf2n r.2.2)
      ((1 / 2 : ℝ) * empLabelL1Dist r.1 r.2.1))).comp
    (by fun_prop : Measurable fun q :
      ((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) × (Fin (2 * n) → Fin C) ↦
      (datasetLabels q.1.1, datasetLabels q.1.2.1, q.2))

private theorem integrable_predLaw_hD
    (P : Measure (((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) × (Fin (2 * n) → Fin C)))
    [IsProbabilityMeasure P] :
    Integrable (fun q ↦ hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
      (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))) P :=
  Integrable.of_mem_Icc 0 2 measurable_predLaw_hD.aemeasurable
    (Filter.Eventually.of_forall fun _ ↦
      hD_mem_Icc (empZeroOneLoss_mem_Icc _ _) (empZeroOneLoss_mem_Icc _ _))

private theorem integrable_predLaw_hLabelShift
    (P : Measure (((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) × (Fin (2 * n) → Fin C)))
    [IsProbabilityMeasure P] :
    Integrable (fun q ↦ hLabelShift (datasetLabels q.1.1) (datasetLabels q.1.2.1)
      (firstHalf2n q.2) (secondHalf2n q.2)
      ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels q.1.1) (datasetLabels q.1.2.1))) P :=
  Integrable.of_mem_Icc 0 2 measurable_predLaw_hLabelShift.aemeasurable
    (Filter.Eventually.of_forall fun q ↦ by
      rw [hLabelShift_def]
      have hε := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (empLabelL1Dist_nonneg (datasetLabels q.1.1) (datasetLabels q.1.2.1))
      exact ⟨hC_nonneg _ _ hε,
        hC_le_two (empZeroOneLoss_mem_Icc _ _) (empZeroOneLoss_mem_Icc _ _) hε⟩)

/-- Expected empirical label-discrepancy residual
$\mathbb{E}[h_{\mathbf{Y}, \mathbf{Y}', \hat{\mathbf{Y}}, \hat{\mathbf{Y}}'}
(\frac{1}{2}\|\hat{p}_{\mathbf{Y}} - \hat{p}_{\mathbf{Y}'}\|_1)]$ under `predLawP1`. -/
noncomputable def empLabelDiffResidual (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C)) : ℝ :=
  ∫ q, hLabelShift (datasetLabels q.1.1) (datasetLabels q.1.2.1)
      (firstHalf2n q.2) (secondHalf2n q.2)
      ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels q.1.1) (datasetLabels q.1.2.1))
    ∂(predLawP1 μ n alg enc dec)

/-- Unfolding identity for `empLabelDiffResidual`. -/
theorem empLabelDiffResidual_def (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C)) :
    empLabelDiffResidual μ n alg enc dec =
      ∫ q, hLabelShift (datasetLabels q.1.1) (datasetLabels q.1.2.1)
          (firstHalf2n q.2) (secondHalf2n q.2)
          ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels q.1.1) (datasetLabels q.1.2.1))
        ∂(predLawP1 μ n alg enc dec) := by rfl

/-- Nonnegativity of `empLabelDiffResidual`. -/
theorem empLabelDiffResidual_nonneg (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C)) :
    0 ≤ empLabelDiffResidual μ n alg enc dec := by
  rw [empLabelDiffResidual_def]
  exact integral_nonneg fun _ ↦ by
    rw [hLabelShift_def]; exact hC_nonneg _ _ (mul_nonneg (by norm_num) (empLabelL1Dist_nonneg _ _))

/-- Upper bound `empLabelDiffResidual ≤ 2` for Markov learning pipelines. -/
theorem empLabelDiffResidual_le_two (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc] [IsMarkovKernel dec] :
    empLabelDiffResidual μ n alg enc dec ≤ 2 := by
  rw [empLabelDiffResidual_def]
  refine (integral_mono (integrable_predLaw_hLabelShift _) (integrable_const 2) fun _ ↦ ?_).trans_eq
    (by simp)
  rw [hLabelShift_def]
  exact hC_le_two (empZeroOneLoss_mem_Icc _ _) (empZeroOneLoss_mem_Icc _ _)
    (mul_nonneg (by norm_num) (empLabelL1Dist_nonneg _ _))

/-- Finite-MDL in-expectation $h_D$ generalization bound: for $n \ge 3$ and any symmetric prior
$\mathbf{Q}$ with finite $\mathrm{MDL}(\mathbf{Q})$, the expected binary Jensen-Shannon risk
divergence is bounded by $\frac{2}{\ln 2}\frac{\mathrm{MDL}(\mathbf{Q}) + \ln n}{n}$ plus the
label-discrepancy residual. -/
theorem generalization_exp_hD (hn : 3 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc]
    [IsMarkovKernel dec] [IsMarkovKernel Q]
    (hQ : IsSymmetricPrior Q) (hMDL : mdlENNReal μ n alg enc Q ≠ ⊤) :
    ∫ q, hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
          (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
        ∂(predLawP1 μ n alg enc dec) ≤
      (2 / Real.log 2) * ((mdl μ n alg enc Q + Real.log n) / n) +
        empLabelDiffResidual μ n alg enc dec := by
  set P₁ := predLawP1 μ n alg enc dec; set P₂ := predLawP2 μ n alg dec Q
  set c : ℝ := (n : ℝ) * Real.log 2 / 2
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := div_pos (mul_pos hn_pos log_two_pos) zero_lt_two
  let f1 := fun q :
      ((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) × (Fin (2 * n) → Fin C) ↦
    hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
      (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
  let f2 := fun q :
      ((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) × (Fin (2 * n) → Fin C) ↦
    hLabelShift (datasetLabels q.1.1) (datasetLabels q.1.2.1) (firstHalf2n q.2) (secondHalf2n q.2)
      ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels q.1.1) (datasetLabels q.1.2.1))
  let g := fun q ↦ c * (f1 q - f2 q)
  have hf1 : Integrable f1 P₁ := integrable_predLaw_hD P₁
  have hf2 : Integrable f2 P₁ := integrable_predLaw_hLabelShift P₁
  have hexp : Integrable (fun q ↦ Real.exp (g q)) P₂ := integrable_predLawP2_exp_hD μ alg dec Q
  have hdv := (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    ((hf1.sub hf2).const_mul c) hexp).trans (klDiv_predLawP1_predLawP2_le μ n alg enc dec Q)
  have hdv_real : ∫ q, g q ∂P₁ - Real.log (∫ q, Real.exp (g q) ∂P₂) ≤ mdl μ n alg enc Q := by
    rw [mdl_def]; exact (ENNReal.ofReal_le_iff_le_toReal hMDL).mp hdv
  have hexp_pos : 0 < ∫ q, Real.exp (g q) ∂P₂ := by
    refine (Real.exp_pos (-2 * c)).trans_le
      ((by simp : Real.exp (-2 * c) = ∫ _, Real.exp (-2 * c) ∂P₂).trans_le
        (integral_mono (integrable_const _) hexp fun q ↦ Real.exp_le_exp.mpr ?_))
    have h0 := hD_nonneg (empZeroOneLoss_mem_Icc (datasetLabels q.1.2.1) (secondHalf2n q.2))
      (empZeroOneLoss_mem_Icc (datasetLabels q.1.1) (firstHalf2n q.2))
    have h2 : f2 q ≤ 2 := by
      dsimp [f2]; rw [hLabelShift_def]
      exact hC_le_two (empZeroOneLoss_mem_Icc _ _) (empZeroOneLoss_mem_Icc _ _)
        (mul_nonneg (by norm_num) (empLabelL1Dist_nonneg _ _))
    dsimp [g, f1]; nlinarith
  have hlog_le := Real.log_le_log hexp_pos (predLawP2_mgf_le_n hn μ alg dec Q hQ)
  have hint_g : ∫ q, g q ∂P₁ = c * (∫ q, f1 q ∂P₁ - empLabelDiffResidual μ n alg enc dec) := by
    dsimp [g]; rw [integral_const_mul, integral_sub hf1 hf2, empLabelDiffResidual_def]
  have hdiv : ∫ q, f1 q ∂P₁ - empLabelDiffResidual μ n alg enc dec ≤
      (mdl μ n alg enc Q + Real.log n) / c := (le_div_iff₀' hc_pos).mpr (by linarith)
  have halg : (mdl μ n alg enc Q + Real.log n) / c =
      (2 / Real.log 2) * ((mdl μ n alg enc Q + Real.log n) / n) := by
    dsimp [c]; have := hn_pos.ne'; have := log_two_pos.ne'; field_simp
  linarith

/-- Unconditional extended-nonnegative in-expectation $h_D$ generalization bound for $n \ge 3$ and
any symmetric prior $\mathbf{Q}$, remaining sound when $\mathrm{MDL}(\mathbf{Q}) = \infty$. -/
theorem generalization_exp_hD_ennreal (hn : 3 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc]
    [IsMarkovKernel dec] [IsMarkovKernel Q] (hQ : IsSymmetricPrior Q) :
    ENNReal.ofReal
        (∫ q, hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
            (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
          ∂(predLawP1 μ n alg enc dec)) ≤
      ENNReal.ofReal (2 / Real.log 2) *
        ((mdlENNReal μ n alg enc Q + ENNReal.ofReal (Real.log n)) / n) +
        ENNReal.ofReal (empLabelDiffResidual μ n alg enc dec) := by
  by_cases hMDL : mdlENNReal μ n alg enc Q = ⊤
  · have hc0 : ENNReal.ofReal (2 / Real.log 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (div_pos zero_lt_two log_two_pos)).ne'
    rw [hMDL, top_add, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n),
      ENNReal.mul_top hc0, top_add]
    exact le_top
  · have hreal := generalization_exp_hD hn μ alg enc dec Q hQ hMDL
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hmdl_nn : 0 ≤ mdl μ n alg enc Q := mdl_nonneg μ n alg enc Q
    have hres_nn := empLabelDiffResidual_nonneg μ n alg enc dec
    have hc_nn : 0 ≤ 2 / Real.log 2 := div_nonneg zero_le_two log_two_pos.le
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg hc_nn (div_nonneg (add_nonneg hmdl_nn hlogn) hn_pos.le))
        hres_nn,
      ENNReal.ofReal_mul hc_nn, ENNReal.ofReal_div_of_pos hn_pos,
      ENNReal.ofReal_add hmdl_nn hlogn, mdl_def, ENNReal.ofReal_toReal hMDL, ENNReal.ofReal_natCast]

/-- Specialization of `generalization_exp_hD_ennreal` to sample sizes $n \ge 10$. -/
theorem generalization_exp_hD_ennreal_of_ten_le (hn : 10 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc]
    [IsMarkovKernel dec] [IsMarkovKernel Q] (hQ : IsSymmetricPrior Q) :
    ENNReal.ofReal
        (∫ q, hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
            (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
          ∂(predLawP1 μ n alg enc dec)) ≤
      ENNReal.ofReal (2 / Real.log 2) *
        ((mdlENNReal μ n alg enc Q + ENNReal.ofReal (Real.log n)) / n) +
        ENNReal.ofReal (empLabelDiffResidual μ n alg enc dec) :=
  generalization_exp_hD_ennreal (by omega) μ alg enc dec Q hQ

/-- Specialization of `generalization_exp_hD` to sample sizes $n \ge 10$. -/
theorem generalization_exp_hD_of_ten_le (hn : 10 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc]
    [IsMarkovKernel dec] [IsMarkovKernel Q]
    (hQ : IsSymmetricPrior Q) (hMDL : mdlENNReal μ n alg enc Q ≠ ⊤) :
    ∫ q, hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
          (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
        ∂(predLawP1 μ n alg enc dec) ≤
      (2 / Real.log 2) * ((mdl μ n alg enc Q + Real.log n) / n) +
        empLabelDiffResidual μ n alg enc dec :=
  generalization_exp_hD (by omega) μ alg enc dec Q hQ hMDL

end InExpectationBound

/-! ### 2. Realizable & Unrealizable Expected Generalization Corollaries and $\ell_1$ Label Bound -/

section CorollariesAndL1Bound

variable {X U We Wd : Type*} [MeasurableSpace X] [MeasurableSpace U]
  [MeasurableSpace We] [MeasurableSpace Wd] {C n : ℕ}

private theorem integral_postPred2nKernel_proj (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) [IsMarkovKernel enc] [IsMarkovKernel dec]
    (s s' s₀ : Fin n → X × Fin C) (w : We × Wd)
    (proj : (Fin (2 * n) → Fin C) → Fin n → Fin C) (idx : Fin n → Fin (2 * n))
    (hproj : ∀ v i, proj v i = v (idx i))
    (hfeat : ∀ i, concat2n (datasetFeatures s) (datasetFeatures s') (idx i) = (s₀ i).1) :
    ∫ yHat2n, empZeroOneLoss (datasetLabels s₀) (proj yHat2n)
        ∂(postPred2nKernel n enc dec (s, s', w)) = empRisk enc dec s₀ w := by
  simp only [empRisk_def, empZeroOneLoss_def, integral_div]
  rw [integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [postPred2nKernel_apply]
  have hmp := MeasureTheory.measurePreserving_eval
    (fun j : Fin (2 * n) ↦
      predKernel enc dec (concat2n (datasetFeatures s) (datasetFeatures s') j, w)) (idx i)
  have hf : Measurable (fun c : Fin C ↦ if c ≠ (s₀ i).2 then (1 : ℝ) else 0) :=
    Measurable.of_discrete
  have hmap := integral_map (measurable_pi_apply (idx i)).aemeasurable hf.aestronglyMeasurable
    (μ := Measure.pi (fun j : Fin (2 * n) ↦
      predKernel enc dec (concat2n (datasetFeatures s) (datasetFeatures s') j, w)))
  rw [hmp.map_eq, hfeat i] at hmap
  simp only [datasetLabels_apply, hproj] at hmap ⊢
  rw [← hmap, sampleLoss_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [ne_comm])

private theorem integral_postPred2nKernel_firstHalf2n (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) [IsMarkovKernel enc] [IsMarkovKernel dec]
    (s s' : Fin n → X × Fin C) (w : We × Wd) :
    ∫ yHat2n, empZeroOneLoss (datasetLabels s) (firstHalf2n yHat2n)
        ∂(postPred2nKernel n enc dec (s, s', w)) = empRisk enc dec s w :=
  integral_postPred2nKernel_proj enc dec s s' s w firstHalf2n (fun i ↦ ⟨i.1, by omega⟩)
    firstHalf2n_apply (fun i ↦ by rw [concat2n_apply_lt _ _ i.2, datasetFeatures_apply])

private theorem integral_postPred2nKernel_secondHalf2n (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) [IsMarkovKernel enc] [IsMarkovKernel dec]
    (s s' : Fin n → X × Fin C) (w : We × Wd) :
    ∫ yHat2n, empZeroOneLoss (datasetLabels s') (secondHalf2n yHat2n)
        ∂(postPred2nKernel n enc dec (s, s', w)) = empRisk enc dec s' w :=
  integral_postPred2nKernel_proj enc dec s s' s' w secondHalf2n (fun i ↦ ⟨n + i.1, by omega⟩)
    secondHalf2n_apply (fun i ↦ by
      rw [concat2n_apply_ge _ _ (Nat.le_add_right n i.1), datasetFeatures_apply]
      exact congrArg (fun k : Fin n ↦ (s' k).1) (Fin.ext (by dsimp; omega)))

private theorem integrable_empRisk_compProd (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc] [IsMarkovKernel dec] :
    Integrable (fun sw ↦ empRisk enc dec sw.1 sw.2) (sampleLaw μ n ⊗ₘ alg) :=
  Integrable.of_mem_Icc 0 1 (measurable_empRisk enc dec).aemeasurable
    (Filter.Eventually.of_forall fun sw ↦
      ⟨empRisk_nonneg enc dec sw.1 sw.2, empRisk_le_one enc dec sw.1 sw.2⟩)

private theorem integrable_popRisk_compProd (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc] [IsMarkovKernel dec] :
    Integrable (fun sw ↦ popRisk μ enc dec sw.2) (sampleLaw μ n ⊗ₘ alg) :=
  Integrable.of_mem_Icc 0 1 ((measurable_popRisk μ enc dec).comp measurable_snd).aemeasurable
    (Filter.Eventually.of_forall fun sw ↦
      ⟨popRisk_nonneg μ enc dec sw.2, popRisk_le_one μ enc dec sw.2⟩)

/-- Projection of first-half empirical 0-1 loss under `predLawP1` reduces to `baseSS'WLaw`. -/
theorem integral_predLawP1_firstHalf2n_eq_base (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc] [IsMarkovKernel dec] :
    ∫ q, empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2) ∂(predLawP1 μ n alg enc dec) =
      ∫ p, empRisk enc dec p.1 p.2.2 ∂(baseSS'WLaw μ n alg) := by
  have hint : Integrable (fun q ↦ empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
      (predLawP1 μ n alg enc dec) :=
    Integrable.of_mem_Icc 0 1 (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ empZeroOneLoss_mem_Icc _ _)
  rw [predLawP1_def] at hint ⊢; rw [Measure.integral_compProd hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
    integral_postPred2nKernel_firstHalf2n enc dec p.1 p.2.1 p.2.2)

/-- Projection of second-half empirical 0-1 loss under `predLawP1` reduces to `baseSS'WLaw`. -/
theorem integral_predLawP1_secondHalf2n_eq_base (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc] [IsMarkovKernel dec] :
    ∫ q, empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2) ∂(predLawP1 μ n alg enc dec) =
      ∫ p, empRisk enc dec p.2.1 p.2.2 ∂(baseSS'WLaw μ n alg) := by
  have hint : Integrable (fun q ↦ empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
      (predLawP1 μ n alg enc dec) :=
    Integrable.of_mem_Icc 0 1 (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ empZeroOneLoss_mem_Icc _ _)
  rw [predLawP1_def] at hint ⊢; rw [Measure.integral_compProd hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦
    integral_postPred2nKernel_secondHalf2n enc dec p.1 p.2.1 p.2.2)

/-- Expected first-half empirical 0-1 loss under `predLawP1` equals expected empirical risk. -/
theorem integral_predLawP1_firstHalf2n (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc] [IsMarkovKernel dec] :
    ∫ q, empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2) ∂(predLawP1 μ n alg enc dec) =
      ∫ sw, empRisk enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ alg) := by
  rw [integral_predLawP1_firstHalf2n_eq_base, baseSS'WLaw_def]
  have hint2 : Integrable (fun p : (Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd) ↦
      empRisk enc dec p.1 p.2.2)
      (sampleLaw μ n ⊗ₘ (Kernel.const (Fin n → X × Fin C) (sampleLaw μ n) ×ₖ alg)) :=
    Integrable.of_mem_Icc 0 1 ((measurable_empRisk enc dec).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).aemeasurable
      (Filter.Eventually.of_forall fun p ↦ ⟨empRisk_nonneg _ _ _ _, empRisk_le_one _ _ _ _⟩)
  rw [Measure.integral_compProd hint2,
    Measure.integral_compProd (integrable_empRisk_compProd μ n alg enc dec)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [Kernel.prod_apply, Kernel.const_apply]
  have hint_p : Integrable (fun r : (Fin n → X × Fin C) × (We × Wd) ↦ empRisk enc dec s r.2)
      ((sampleLaw μ n).prod (alg s)) :=
    Integrable.of_mem_Icc 0 1 (((measurable_empRisk enc dec).comp
      (measurable_const.prodMk measurable_id)).comp measurable_snd).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ⟨empRisk_nonneg _ _ _ _, empRisk_le_one _ _ _ _⟩)
  rw [integral_prod _ hint_p]; simp

/-- Expected second-half empirical 0-1 loss under `predLawP1` equals expected population risk. -/
theorem integral_predLawP1_secondHalf2n (hn : 0 < n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc] [IsMarkovKernel dec] :
    ∫ q, empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2) ∂(predLawP1 μ n alg enc dec) =
      ∫ sw, popRisk μ enc dec sw.2 ∂(sampleLaw μ n ⊗ₘ alg) := by
  rw [integral_predLawP1_secondHalf2n_eq_base, baseSS'WLaw_def]
  have hint2 : Integrable (fun p : (Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd) ↦
      empRisk enc dec p.2.1 p.2.2)
      (sampleLaw μ n ⊗ₘ (Kernel.const (Fin n → X × Fin C) (sampleLaw μ n) ×ₖ alg)) :=
    Integrable.of_mem_Icc 0 1 ((measurable_empRisk enc dec).comp measurable_snd).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ⟨empRisk_nonneg _ _ _ _, empRisk_le_one _ _ _ _⟩)
  rw [Measure.integral_compProd hint2,
    Measure.integral_compProd (integrable_popRisk_compProd μ n alg enc dec)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [Kernel.prod_apply, Kernel.const_apply]
  have hint_p : Integrable (fun r : (Fin n → X × Fin C) × (We × Wd) ↦ empRisk enc dec r.1 r.2)
      ((sampleLaw μ n).prod (alg s)) :=
    Integrable.of_mem_Icc 0 1 (measurable_empRisk enc dec).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ⟨empRisk_nonneg _ _ _ _, empRisk_le_one _ _ _ _⟩)
  rw [integral_prod_symm _ hint_p]
  exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦
    integral_sampleLaw_empRisk hn μ enc dec w)

/-- Convexity Jensen bridge from expected population and empirical risks to the $h_D$ expectation
under `predLawP1`. -/
theorem hD_expected_risks_le_integral_predLawP1 (hn : 0 < n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc] [IsMarkovKernel dec] :
    hD (∫ sw, popRisk μ enc dec sw.2 ∂(sampleLaw μ n ⊗ₘ alg))
        (∫ sw, empRisk enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ alg)) ≤
      ∫ q, hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
          (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
        ∂(predLawP1 μ n alg enc dec) := by
  set P₁ := predLawP1 μ n alg enc dec
  let u1 := fun q :
      ((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) × (Fin (2 * n) → Fin C) ↦
    empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2)
  let u2 := fun q :
      ((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) × (Fin (2 * n) → Fin C) ↦
    empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2)
  have hu1 : Integrable u1 P₁ := Integrable.of_mem_Icc 0 1 (by unfold u1; fun_prop)
    (Filter.Eventually.of_forall fun _ ↦ empZeroOneLoss_mem_Icc _ _)
  have hu2 : Integrable u2 P₁ := Integrable.of_mem_Icc 0 1 (by unfold u2; fun_prop)
    (Filter.Eventually.of_forall fun _ ↦ empZeroOneLoss_mem_Icc _ _)
  have hj := ConvexOn.map_integral_le convexOn_hD continuousOn_hD (isClosed_Icc.prod isClosed_Icc)
    (Filter.Eventually.of_forall fun _ ↦ ⟨empZeroOneLoss_mem_Icc _ _, empZeroOneLoss_mem_Icc _ _⟩)
    (hu1.prodMk hu2) (integrable_predLaw_hD P₁)
  have hfst : (∫ q, (u1 q, u2 q) ∂P₁).1 = ∫ q, u1 q ∂P₁ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm (hu1.prodMk hu2)).symm
  have hsnd : (∫ q, (u1 q, u2 q) ∂P₁).2 = ∫ q, u2 q ∂P₁ :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm (hu1.prodMk hu2)).symm
  rw [hfst, hsnd] at hj
  simpa only [u1, u2, P₁, integral_predLawP1_secondHalf2n hn μ alg enc dec,
    integral_predLawP1_firstHalf2n μ n alg enc dec] using hj

/-- Expected generalization error equals expected population risk minus expected empirical risk. -/
theorem integral_genError_eq_sub (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc] [IsMarkovKernel dec] :
    ∫ sw, genError μ enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ alg) =
      (∫ sw, popRisk μ enc dec sw.2 ∂(sampleLaw μ n ⊗ₘ alg)) -
        (∫ sw, empRisk enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ alg)) := by
  simp_rw [genError_def]
  exact integral_sub (integrable_popRisk_compProd μ n alg enc dec)
    (integrable_empRisk_compProd μ n alg enc dec)

/-- Expected population risk lies in `[0, 1]`. -/
theorem integral_popRisk_mem_Icc (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc] [IsMarkovKernel dec] :
    (∫ sw, popRisk μ enc dec sw.2 ∂(sampleLaw μ n ⊗ₘ alg)) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg fun sw ↦ popRisk_nonneg μ enc dec sw.2,
    (integral_mono (integrable_popRisk_compProd μ n alg enc dec) (integrable_const 1)
      fun sw ↦ popRisk_le_one μ enc dec sw.2).trans_eq (by simp)⟩

/-- Expected empirical risk lies in `[0, 1]`. -/
theorem integral_empRisk_mem_Icc (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc] [IsMarkovKernel dec] :
    (∫ sw, empRisk enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ alg)) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg fun sw ↦ empRisk_nonneg enc dec sw.1 sw.2,
    (integral_mono (integrable_empRisk_compProd μ n alg enc dec) (integrable_const 1)
      fun sw ↦ empRisk_le_one enc dec sw.1 sw.2).trans_eq (by simp)⟩

/-- Realizable expected generalization bound in terms of $h_D$: when expected empirical risk
vanishes, expected generalization error is bounded by the $h_D$ expectation under `predLawP1`. -/
theorem expected_genError_le_integral_hD_of_realizable (hn : 0 < n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc] [IsMarkovKernel dec]
    (hReal : ∫ sw, empRisk enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ alg) = 0) :
    ∫ sw, genError μ enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ alg) ≤
      ∫ q, hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
          (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
        ∂(predLawP1 μ n alg enc dec) := by
  have hj := hD_expected_risks_le_integral_predLawP1 hn μ alg enc dec
  rw [integral_genError_eq_sub, hReal, sub_zero]; rw [hReal] at hj
  exact (le_hD_zero (integral_popRisk_mem_Icc μ n alg enc dec)).trans hj

/-- Realizable MDL generalization bound: when expected empirical risk vanishes and $n \ge 3$,
expected generalization error is bounded by
$\frac{2}{\ln 2}\frac{\mathrm{MDL}(\mathbf{Q}) + \ln n}{n}$ plus `empLabelDiffResidual`. -/
theorem expected_genError_le_of_realizable (hn : 3 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc]
    [IsMarkovKernel dec] [IsMarkovKernel Q]
    (hQ : IsSymmetricPrior Q) (hMDL : mdlENNReal μ n alg enc Q ≠ ⊤)
    (hReal : ∫ sw, empRisk enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ alg) = 0) :
    ∫ sw, genError μ enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ alg) ≤
      (2 / Real.log 2) * ((mdl μ n alg enc Q + Real.log n) / n) +
        empLabelDiffResidual μ n alg enc dec :=
  (expected_genError_le_integral_hD_of_realizable (by omega) μ alg enc dec hReal).trans
    (generalization_exp_hD hn μ alg enc dec Q hQ hMDL)

/-- Unrealizable squared expected generalization bound in terms of $h_D$: the square of the
expected generalization error is bounded by the $h_D$ expectation under `predLawP1`. -/
theorem sq_expected_genError_le_integral_hD (hn : 0 < n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc] [IsMarkovKernel dec] :
    (∫ sw, genError μ enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ alg)) ^ 2 ≤
      ∫ q, hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
          (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
        ∂(predLawP1 μ n alg enc dec) := by
  rw [integral_genError_eq_sub]
  exact (sub_sq_le_hD (integral_popRisk_mem_Icc μ n alg enc dec)
    (integral_empRisk_mem_Icc μ n alg enc dec)).trans
    (hD_expected_risks_le_integral_predLawP1 hn μ alg enc dec)

/-- Unrealizable squared MDL generalization bound: for $n \ge 3$ and any symmetric prior
$\mathbf{Q}$ with finite $\mathrm{MDL}(\mathbf{Q})$, the squared expected generalization error is
bounded by $\frac{2}{\ln 2}\frac{\mathrm{MDL}(\mathbf{Q}) + \ln n}{n}$ plus
`empLabelDiffResidual`. -/
theorem sq_expected_genError_le (hn : 3 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc]
    [IsMarkovKernel dec] [IsMarkovKernel Q]
    (hQ : IsSymmetricPrior Q) (hMDL : mdlENNReal μ n alg enc Q ≠ ⊤) :
    (∫ sw, genError μ enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ alg)) ^ 2 ≤
      (2 / Real.log 2) * ((mdl μ n alg enc Q + Real.log n) / n) +
        empLabelDiffResidual μ n alg enc dec :=
  (sq_expected_genError_le_integral_hD (by omega) μ alg enc dec).trans
    (generalization_exp_hD hn μ alg enc dec Q hQ hMDL)

/-- Expected $\ell_1$ label-discrepancy bound: for $0 < n$ and any probability distribution $\mu$
on $X \times \mathrm{Fin}\,C$, the expected $\ell_1$ distance between two independent empirical
label distributions is at most $\sqrt{2 C / n}$. -/
theorem integral_empLabelL1Dist_le (hn : 0 < n) (μ : Measure (X × Fin C))
    [IsProbabilityMeasure μ] :
    ∫ p, empLabelL1Dist (datasetLabels p.1) (datasetLabels p.2)
        ∂((sampleLaw μ n).prod (sampleLaw μ n)) ≤ Real.sqrt (2 * (C : ℝ) / n) := by
  set ν := (sampleLaw μ n).prod (sampleLaw μ n)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let diff : Fin C → (Fin n → X × Fin C) × (Fin n → X × Fin C) → ℝ := fun c p ↦
    empLabelDist (datasetLabels p.1) c - empLabelDist (datasetLabels p.2) c
  have hm_diff : ∀ c, Measurable (diff c) := fun c ↦ by unfold diff; fun_prop
  have habs_le : ∀ c p, |diff c p| ≤ 1 := fun c p ↦ abs_sub_le_iff.mpr
    ⟨by linarith [empLabelDist_le_one (datasetLabels p.1) c,
          empLabelDist_nonneg (datasetLabels p.2) c],
     by linarith [empLabelDist_le_one (datasetLabels p.2) c,
          empLabelDist_nonneg (datasetLabels p.1) c]⟩
  have hint_abs : ∀ c, Integrable (fun p ↦ |diff c p|) ν := fun c ↦
    Integrable.of_mem_Icc 0 1 (continuous_abs.measurable.comp (hm_diff c)).aemeasurable
      (Filter.Eventually.of_forall fun p ↦ ⟨abs_nonneg _, habs_le c p⟩)
  have hint_sq : ∀ c, Integrable (fun p ↦ diff c p ^ 2) ν := fun c ↦
    Integrable.of_mem_Icc 0 1 ((hm_diff c).pow_const 2).aemeasurable
      (Filter.Eventually.of_forall fun p ↦
        ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).mpr (habs_le c p)⟩)
  have hcs_prob : ∀ c : Fin C, (∫ p, |diff c p| ∂ν) ^ 2 ≤ ∫ p, diff c p ^ 2 ∂ν := fun c ↦ by
    simpa only [Function.comp_def, sq_abs] using
      ConvexOn.map_integral_le (convexOn_pow 2) (continuous_pow 2).continuousOn isClosed_Ici
        (Filter.Eventually.of_forall fun p ↦ abs_nonneg (diff c p)) (hint_abs c)
        (by simpa only [Function.comp_def, sq_abs] using hint_sq c)
  let pc : Fin C → ℝ := fun c ↦ μ.real {z : X × Fin C | z.2 = c}
  have hvar_c : ∀ c : Fin C, ∫ p, diff c p ^ 2 ∂ν ≤ 2 * pc c / n := fun c ↦ by
    let ind : (X × Fin C) → ℝ := fun z ↦ if z.2 = c then 1 else 0
    have hm_ind : Measurable ind :=
      Measurable.ite (measurable_snd (MeasurableSet.singleton c)) measurable_const measurable_const
    have hind_int : ∫ z, ind z ∂μ = pc c := by
      have heq : ind = {z : X × Fin C | z.2 = c}.indicator 1 := by
        ext z; by_cases h : z.2 = c <;> simp [ind, h]
      rw [heq]; exact integral_indicator_one (measurable_snd (MeasurableSet.singleton c))
    let ξ : Fin n → (Fin n → X × Fin C) → ℝ := fun i s ↦ ind (s i) - pc c
    have hm_ξ : ∀ i, Measurable (ξ i) := fun i ↦
      (hm_ind.comp (measurable_pi_apply i)).sub measurable_const
    have hpc_nn : 0 ≤ pc c := measureReal_nonneg
    have hpc_le : pc c ≤ 1 := measureReal_le_one
    have hint_ξ : ∀ i, Integrable (ξ i) (sampleLaw μ n) := fun i ↦
      Integrable.of_mem_Icc (-1) 1 (hm_ξ i).aemeasurable
        (Filter.Eventually.of_forall fun s ↦ by
          dsimp [ξ, ind]; split_ifs <;> constructor <;> linarith)
    have hmean_ξ : ∀ i, ∫ s, ξ i s ∂(sampleLaw μ n) = 0 := fun i ↦ by
      rw [sampleLaw_def]
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i
      have hm_sub : Measurable (fun z : X × Fin C ↦ ind z - pc c) := hm_ind.sub measurable_const
      have hmap := integral_map (measurable_pi_apply i).aemeasurable hm_sub.aestronglyMeasurable
        (μ := Measure.pi fun _ : Fin n ↦ μ)
      rw [hmp.map_eq] at hmap
      rw [← hmap, integral_sub (Integrable.of_mem_Icc 0 1 hm_ind.aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ by dsimp [ind]; split_ifs <;> norm_num))
        (integrable_const _), hind_int, integral_const, probReal_univ, one_smul, sub_self]
    have hcov_ξ : ∀ i j : Fin n,
        ∫ s, ξ i s * ξ j s ∂(sampleLaw μ n) = if i = j then pc c * (1 - pc c) else 0 := by
      intro i j; by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; rw [sampleLaw_def]
        have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i
        have hm_sq : Measurable (fun z : X × Fin C ↦ (ind z - pc c) * (ind z - pc c)) :=
          (hm_ind.sub measurable_const).mul (hm_ind.sub measurable_const)
        have hmap := integral_map (measurable_pi_apply i).aemeasurable hm_sq.aestronglyMeasurable
          (μ := Measure.pi fun _ : Fin n ↦ μ)
        rw [hmp.map_eq] at hmap; rw [← hmap]
        have hlin_ind : (fun z : X × Fin C ↦ (ind z - pc c) * (ind z - pc c)) =
            fun z ↦ (1 - 2 * pc c) * ind z + pc c ^ 2 := by ext z; dsimp [ind]; split_ifs <;> ring
        have hint_ind : Integrable ind μ := Integrable.of_mem_Icc 0 1 hm_ind.aemeasurable
          (Filter.Eventually.of_forall fun _ ↦ by dsimp [ind]; split_ifs <;> norm_num)
        rw [hlin_ind, integral_add (hint_ind.const_mul _) (integrable_const _),
          integral_const_mul, hind_int, integral_const, probReal_univ, one_smul]; ring
      · simp only [hij, ↓reduceIte]; rw [sampleLaw_def]
        have hm_sub : Measurable (fun z : X × Fin C ↦ ind z - pc c) := hm_ind.sub measurable_const
        have hindep := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ μ)
          (fun _ ↦ hm_sub.aemeasurable)).indepFun hij
        rw [hindep.integral_fun_mul_eq_mul_integral
          ((hm_sub.comp (measurable_pi_apply i)).aestronglyMeasurable)
          ((hm_sub.comp (measurable_pi_apply j)).aestronglyMeasurable),
          ← sampleLaw_def]
        exact mul_eq_zero_of_left (hmean_ξ i) _
    let empC : (Fin n → X × Fin C) → ℝ := fun s ↦ empLabelDist (datasetLabels s) c - pc c
    have hempC_eq : ∀ s, empC s = (∑ i : Fin n, ξ i s) / n := fun s ↦ by
      dsimp [empC, ξ, ind]; rw [empLabelDist_def]
      have hcard : ((Finset.univ.filter fun i : Fin n ↦ datasetLabels s i = c).card : ℝ) =
          ∑ i : Fin n, if (s i).2 = c then (1 : ℝ) else 0 := by
        simp [Finset.sum_boole, datasetLabels_apply]
      rw [hcard, Finset.sum_sub_distrib]; simp [sub_div, mul_div_cancel_left₀ _ hn0]
    have hm_empC : Measurable empC := (by fun_prop : Measurable fun s ↦
      empLabelDist (datasetLabels s) c).sub measurable_const
    have hint_empC : Integrable empC (sampleLaw μ n) :=
      Integrable.of_mem_Icc (-1) 1 hm_empC.aemeasurable (Filter.Eventually.of_forall fun s ↦
        ⟨by linarith [empLabelDist_nonneg (datasetLabels s) c],
         by linarith [empLabelDist_le_one (datasetLabels s) c]⟩)
    have hint_empC_sq : Integrable (fun s ↦ empC s ^ 2) (sampleLaw μ n) :=
      Integrable.of_mem_Icc 0 1 (hm_empC.pow_const 2).aemeasurable
        (Filter.Eventually.of_forall fun s ↦
          ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).mpr (abs_sub_le_iff.mpr
            ⟨by linarith [empLabelDist_le_one (datasetLabels s) c],
             by linarith [empLabelDist_nonneg (datasetLabels s) c]⟩)⟩)
    have hmean_empC : ∫ s, empC s ∂(sampleLaw μ n) = 0 := by
      simp_rw [hempC_eq, integral_div, integral_finsetSum Finset.univ (fun i _ ↦ hint_ξ i),
        hmean_ξ, Finset.sum_const_zero, zero_div]
    have hsq_empC : ∫ s, empC s ^ 2 ∂(sampleLaw μ n) = pc c * (1 - pc c) / n := by
      have hexp_sq : (fun s ↦ empC s ^ 2) =
          fun s ↦ (∑ i : Fin n, ∑ j : Fin n, ξ i s * ξ j s) / ((n : ℝ) ^ 2) := by
        ext s; rw [hempC_eq s, div_pow, sq (∑ i : Fin n, ξ i s), Finset.sum_mul_sum]
      have hint_ij : ∀ i j : Fin n, Integrable (fun s ↦ ξ i s * ξ j s) (sampleLaw μ n) :=
        fun i j ↦ Integrable.of_mem_Icc (-1) 1 ((hm_ξ i).mul (hm_ξ j)).aemeasurable
          (Filter.Eventually.of_forall fun s ↦ by
            have hi : |ξ i s| ≤ 1 := abs_sub_le_iff.mpr
              ⟨by dsimp [ind]; split_ifs <;> linarith, by dsimp [ind]; split_ifs <;> linarith⟩
            have hj : |ξ j s| ≤ 1 := abs_sub_le_iff.mpr
              ⟨by dsimp [ind]; split_ifs <;> linarith, by dsimp [ind]; split_ifs <;> linarith⟩
            exact abs_le.mp ((abs_mul _ _).trans_le
              (by nlinarith [abs_nonneg (ξ i s), abs_nonneg (ξ j s)])))
      rw [hexp_sq, integral_div, integral_finsetSum Finset.univ (fun i _ ↦
        integrable_finsetSum Finset.univ (fun j _ ↦ hint_ij i j))]
      simp_rw [integral_finsetSum Finset.univ (fun j _ ↦ hint_ij _ j), hcov_ξ]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    have hint_p1 := hint_empC_sq.comp_fst (sampleLaw μ n)
    have hint_p2 := hint_empC_sq.comp_snd (sampleLaw μ n)
    have hint_cross := hint_empC.mul_prod hint_empC
    have hsplit : ∫ p, diff c p ^ 2 ∂ν =
        (∫ p, empC p.1 ^ 2 ∂ν) + (∫ p, empC p.2 ^ 2 ∂ν) - 2 * ∫ p, empC p.1 * empC p.2 ∂ν := by
      have heq : (fun p : (Fin n → X × Fin C) × (Fin n → X × Fin C) ↦ diff c p ^ 2) =
          fun p ↦ (empC p.1 ^ 2 + empC p.2 ^ 2) - 2 * (empC p.1 * empC p.2) := by
        ext p; dsimp [diff, empC]; ring
      rw [heq]
      exact (integral_sub (hint_p1.add hint_p2) (hint_cross.const_mul 2)).trans
        (congrArg₂ Sub.sub (integral_add hint_p1 hint_p2) (integral_const_mul 2 _))
    rw [hsplit, integral_prod_mul (f := empC) (g := empC), hmean_empC, mul_zero, mul_zero,
      sub_zero]
    have hp1_eq : ∫ p : (Fin n → X × Fin C) × (Fin n → X × Fin C), empC p.1 ^ 2 ∂ν =
        pc c * (1 - pc c) / n := by dsimp [ν]; rw [integral_prod _ hint_p1]; simp [hsq_empC]
    have hp2_eq : ∫ p : (Fin n → X × Fin C) × (Fin n → X × Fin C), empC p.2 ^ 2 ∂ν =
        pc c * (1 - pc c) / n := by dsimp [ν]; rw [integral_prod _ hint_p2]; simp [hsq_empC]
    rw [hp1_eq, hp2_eq]
    exact (by ring : pc c * (1 - pc c) / n + pc c * (1 - pc c) / n =
      2 * (pc c * (1 - pc c)) / n).trans_le
      (div_le_div_of_nonneg_right (by nlinarith) hn_pos.le)
  have hsum_pc : ∑ c : Fin C, pc c ≤ 1 := by
    let indC : Fin C → (X × Fin C) → ℝ := fun c z ↦ if z.2 = c then 1 else 0
    have hind_c : ∀ c : Fin C, pc c = ∫ z, indC c z ∂μ := fun c ↦ by
      have heq : indC c = {z : X × Fin C | z.2 = c}.indicator 1 := by
        ext z; by_cases h : z.2 = c <;> simp [indC, h]
      rw [heq]; dsimp only [pc]
      exact (integral_indicator_one (measurable_snd (MeasurableSet.singleton c))).symm
    have hint_c : ∀ c ∈ (Finset.univ : Finset (Fin C)), Integrable (indC c) μ := fun c _ ↦
      Integrable.of_mem_Icc 0 1
        (Measurable.ite (measurable_snd (MeasurableSet.singleton c))
          measurable_const measurable_const).aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ by dsimp [indC]; split_ifs <;> norm_num)
    simp_rw [hind_c]; rw [← integral_finsetSum Finset.univ hint_c]
    rcases Nat.eq_zero_or_pos C with rfl | _
    · simp
    · simp only [indC, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, integral_const,
        probReal_univ, one_smul, le_rfl]
  simp_rw [empLabelL1Dist_def]; rw [integral_finsetSum Finset.univ (fun c _ ↦ hint_abs c)]
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun c _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc (∑ c : Fin C, ∫ p, |diff c p| ∂ν) ^ 2
      = (∑ c : Fin C, (∫ p, |diff c p| ∂ν) * 1) ^ 2 := by simp
    _ ≤ (∑ c : Fin C, (∫ p, |diff c p| ∂ν) ^ 2) * (∑ _ : Fin C, (1 : ℝ) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ ≤ (∑ c : Fin C, (2 * pc c / n)) * C := by
        simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one]
        exact mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum fun c _ ↦ (hcs_prob c).trans (hvar_c c)) (Nat.cast_nonneg C)
    _ = (2 * (C : ℝ) / n) * ∑ c : Fin C, pc c := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ 2 * (C : ℝ) / n :=
        mul_le_of_le_one_right (div_nonneg (by positivity) hn_pos.le) hsum_pc

end CorollariesAndL1Bound

/-! ### 3. High-Probability Tail Generalization Bound -/

section TailBound

variable {X U We Wd : Type*} [MeasurableSpace X] [MeasurableSpace U]
  [MeasurableSpace We] [MeasurableSpace Wd] {C n : ℕ}

/-- Conditional empirical label-shift expectation given $(S, S', W)$ under `postPred2nKernel`. -/
noncomputable def condLabelShift (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) (s s' : Fin n → X × Fin C) (w : We × Wd) : ℝ :=
  ∫ yHat2n, hLabelShift (datasetLabels s) (datasetLabels s')
      (firstHalf2n yHat2n) (secondHalf2n yHat2n)
      ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels s) (datasetLabels s'))
    ∂(postPred2nKernel n enc dec (s, s', w))

/-- Unfolding identity for `condLabelShift`. -/
theorem condLabelShift_def (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) (s s' : Fin n → X × Fin C) (w : We × Wd) :
    condLabelShift n enc dec s s' w =
      ∫ yHat2n, hLabelShift (datasetLabels s) (datasetLabels s')
          (firstHalf2n yHat2n) (secondHalf2n yHat2n)
          ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels s) (datasetLabels s'))
        ∂(postPred2nKernel n enc dec (s, s', w)) := by rfl

/-- Nonnegativity of `condLabelShift`. -/
theorem condLabelShift_nonneg (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) (s s' : Fin n → X × Fin C) (w : We × Wd) :
    0 ≤ condLabelShift n enc dec s s' w := by
  rw [condLabelShift_def]
  exact integral_nonneg fun _ ↦ by
    rw [hLabelShift_def]; exact hC_nonneg _ _ (mul_nonneg (by norm_num) (empLabelL1Dist_nonneg _ _))

/-- Upper bound `condLabelShift ≤ 2` for Markov encoder-decoder kernels. -/
theorem condLabelShift_le_two (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) [IsMarkovKernel enc] [IsMarkovKernel dec]
    (s s' : Fin n → X × Fin C) (w : We × Wd) :
    condLabelShift n enc dec s s' w ≤ 2 := by
  rw [condLabelShift_def]
  refine (integral_mono Integrable.of_finite (integrable_const 2) fun _ ↦ ?_).trans_eq
    (by simp only [integral_const, probReal_univ, one_smul])
  rw [hLabelShift_def]
  exact hC_le_two (empZeroOneLoss_mem_Icc _ _) (empZeroOneLoss_mem_Icc _ _)
    (mul_nonneg (by norm_num) (empLabelL1Dist_nonneg _ _))

/-- Joint measurability of `condLabelShift` on $(S, S', W)$. -/
@[fun_prop]
theorem measurable_condLabelShift (n : ℕ) (enc : Kernel (X × We) U)
    (dec : Kernel (U × Wd) (Fin C)) [IsMarkovKernel enc] [IsMarkovKernel dec] :
    Measurable (fun p : (Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd) ↦
      condLabelShift n enc dec p.1 p.2.1 p.2.2) := by
  have heq : (fun p : (Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd) ↦
        condLabelShift n enc dec p.1 p.2.1 p.2.2) =
      fun p ↦ ∑ yHat2n : Fin (2 * n) → Fin C, (postPred2nKernel n enc dec p {yHat2n}).toReal *
        hLabelShift (datasetLabels p.1) (datasetLabels p.2.1)
          (firstHalf2n yHat2n) (secondHalf2n yHat2n)
          ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels p.1) (datasetLabels p.2.1)) := by
    ext p; rw [condLabelShift_def, integral_fintype Integrable.of_finite]; rfl
  rw [heq]; refine Finset.measurable_fun_sum Finset.univ fun yHat2n _ ↦ ?_
  exact (Kernel.measurable_coe (postPred2nKernel n enc dec)
    (MeasurableSet.singleton yHat2n)).ennreal_toReal.mul
    ((Measurable.of_discrete (f := fun r : (Fin n → Fin C) × (Fin n → Fin C) ↦
      hLabelShift r.1 r.2 (firstHalf2n yHat2n) (secondHalf2n yHat2n)
        ((1 / 2 : ℝ) * empLabelL1Dist r.1 r.2))).comp
      ((measurable_datasetLabels.comp measurable_fst).prodMk
        (measurable_datasetLabels.comp (measurable_fst.comp measurable_snd))))

/-- Tower expectation identity relating `condLabelShift` and `empLabelDiffResidual`. -/
theorem integral_baseSS'WLaw_condLabelShift (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc] [IsMarkovKernel dec] :
    ∫ p, condLabelShift n enc dec p.1 p.2.1 p.2.2 ∂(baseSS'WLaw μ n alg) =
      empLabelDiffResidual μ n alg enc dec := by
  have hint := integrable_predLaw_hLabelShift (predLawP1 μ n alg enc dec)
  rw [empLabelDiffResidual_def, predLawP1_def]; rw [predLawP1_def] at hint
  exact (Measure.integral_compProd hint).symm

private noncomputable def priorMgfVal (n : ℕ) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    (p : (Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) : ℝ :=
  ∫ yHat2n, Real.exp (((n : ℝ) * Real.log 2 / 2) *
      (hD (empZeroOneLoss (datasetLabels p.2.1) (secondHalf2n yHat2n))
          (empZeroOneLoss (datasetLabels p.1) (firstHalf2n yHat2n)) -
        hLabelShift (datasetLabels p.1) (datasetLabels p.2.1)
          (firstHalf2n yHat2n) (secondHalf2n yHat2n)
          ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels p.1) (datasetLabels p.2.1))))
    ∂(priorPred2nKernel n dec Q p)

private theorem hD_empRisk_le_integral_postPred2nKernel (n : ℕ)
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsMarkovKernel enc] [IsMarkovKernel dec] (s s' : Fin n → X × Fin C) (w : We × Wd) :
    hD (empRisk enc dec s' w) (empRisk enc dec s w) ≤
      ∫ yHat2n, hD (empZeroOneLoss (datasetLabels s') (secondHalf2n yHat2n))
          (empZeroOneLoss (datasetLabels s) (firstHalf2n yHat2n))
        ∂(postPred2nKernel n enc dec (s, s', w)) := by
  set P := postPred2nKernel n enc dec (s, s', w)
  let u1 := fun yHat2n : Fin (2 * n) → Fin C ↦
    empZeroOneLoss (datasetLabels s') (secondHalf2n yHat2n)
  let u2 := fun yHat2n : Fin (2 * n) → Fin C ↦
    empZeroOneLoss (datasetLabels s) (firstHalf2n yHat2n)
  have hu1 : Integrable u1 P := Integrable.of_finite
  have hu2 : Integrable u2 P := Integrable.of_finite
  have hj := ConvexOn.map_integral_le convexOn_hD continuousOn_hD (isClosed_Icc.prod isClosed_Icc)
    (Filter.Eventually.of_forall fun _ ↦ ⟨empZeroOneLoss_mem_Icc _ _, empZeroOneLoss_mem_Icc _ _⟩)
    (hu1.prodMk hu2) Integrable.of_finite
  have hfst : (∫ yHat2n, (u1 yHat2n, u2 yHat2n) ∂P).1 = ∫ yHat2n, u1 yHat2n ∂P :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm (hu1.prodMk hu2)).symm
  have hsnd : (∫ yHat2n, (u1 yHat2n, u2 yHat2n) ∂P).2 = ∫ yHat2n, u2 yHat2n ∂P :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm (hu1.prodMk hu2)).symm
  rw [hfst, hsnd] at hj
  simpa only [u1, u2, P, integral_postPred2nKernel_secondHalf2n enc dec s s' w,
    integral_postPred2nKernel_firstHalf2n enc dec s s' w] using hj

private theorem pointwise_tail_of_mgf_le (hn : 3 ≤ n)
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsMarkovKernel enc] [IsMarkovKernel dec] [IsMarkovKernel Q]
    {δ : ℝ} (s s' : Fin n → X × Fin C) (w : We × Wd)
    (hfin : klDiv (latent2nKernel n enc (datasetFeatures s, datasetFeatures s', w.1))
      (Q (s, s', w.1)) ≠ ⊤)
    (hmgf : priorMgfVal n dec Q (s, s', w) ≤ n / δ) :
    hD (empRisk enc dec s' w) (empRisk enc dec s w) ≤
      (2 / Real.log 2) *
        (((klDiv (latent2nKernel n enc (datasetFeatures s, datasetFeatures s', w.1))
            (Q (s, s', w.1))).toReal + Real.log (n / δ)) / n) +
      condLabelShift n enc dec s s' w := by
  set P₁ := postPred2nKernel n enc dec (s, s', w)
  set P₂ := priorPred2nKernel n dec Q (s, s', w)
  set c : ℝ := (n : ℝ) * Real.log 2 / 2
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : 0 < c := div_pos (mul_pos hn_pos log_two_pos) zero_lt_two
  let f1 := fun yHat2n : Fin (2 * n) → Fin C ↦
    hD (empZeroOneLoss (datasetLabels s') (secondHalf2n yHat2n))
      (empZeroOneLoss (datasetLabels s) (firstHalf2n yHat2n))
  let f2 := fun yHat2n : Fin (2 * n) → Fin C ↦
    hLabelShift (datasetLabels s) (datasetLabels s') (firstHalf2n yHat2n) (secondHalf2n yHat2n)
      ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels s) (datasetLabels s'))
  let g := fun yHat2n ↦ c * (f1 yHat2n - f2 yHat2n)
  have hdv := (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (Integrable.of_finite : Integrable g P₁)
    (integrable_priorPred2nKernel_exp_hD dec Q s s' w)).trans
    (klDiv_postPred2nKernel_priorPred2nKernel_le n enc dec Q s s' w)
  have hdv_real := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hdv
  have hexp_pos : 0 < priorMgfVal n dec Q (s, s', w) := by
    rw [priorMgfVal]
    refine (Real.exp_pos (-2 * c)).trans_le
      ((by simp : Real.exp (-2 * c) = ∫ _, Real.exp (-2 * c) ∂P₂).trans_le
        (integral_mono (integrable_const _) Integrable.of_finite fun yHat2n ↦
          Real.exp_le_exp.mpr ?_))
    have h0 := hD_nonneg (empZeroOneLoss_mem_Icc (datasetLabels s') (secondHalf2n yHat2n))
      (empZeroOneLoss_mem_Icc (datasetLabels s) (firstHalf2n yHat2n))
    have h2 : f2 yHat2n ≤ 2 := by
      dsimp [f2]; rw [hLabelShift_def]
      exact hC_le_two (empZeroOneLoss_mem_Icc _ _) (empZeroOneLoss_mem_Icc _ _)
        (mul_nonneg (by norm_num) (empLabelL1Dist_nonneg _ _))
    dsimp [f2] at h2; dsimp [c] at hc_pos ⊢; nlinarith
  have hlog_le : Real.log (∫ yHat2n, Real.exp (g yHat2n) ∂P₂) ≤ Real.log (n / δ) :=
    Real.log_le_log hexp_pos hmgf
  have hint_g : ∫ yHat2n, g yHat2n ∂P₁ =
      c * (∫ yHat2n, f1 yHat2n ∂P₁ - condLabelShift n enc dec s s' w) := by
    dsimp [g]; rw [integral_const_mul, integral_sub Integrable.of_finite Integrable.of_finite,
      condLabelShift_def]
  have hj := hD_empRisk_le_integral_postPred2nKernel n enc dec s s' w
  have hdiv := (le_div_iff₀' hc_pos).mpr
    (show c * (hD (empRisk enc dec s' w) (empRisk enc dec s w) -
        condLabelShift n enc dec s s' w) ≤
      (klDiv (latent2nKernel n enc (datasetFeatures s, datasetFeatures s', w.1))
        (Q (s, s', w.1))).toReal + Real.log (n / δ) by nlinarith)
  have halg : (((klDiv (latent2nKernel n enc (datasetFeatures s, datasetFeatures s', w.1))
        (Q (s, s', w.1))).toReal + Real.log (n / δ)) / c) =
      (2 / Real.log 2) *
        (((klDiv (latent2nKernel n enc (datasetFeatures s, datasetFeatures s', w.1))
            (Q (s, s', w.1))).toReal + Real.log (n / δ)) / n) := by
    dsimp [c]; have := hn_pos.ne'; have := log_two_pos.ne'; field_simp
  linarith

private theorem measureReal_mgf_ge_le (hn : 3 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd)) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel dec] [IsMarkovKernel Q]
    (hQ : IsSymmetricPrior Q) {δ : ℝ} (hδ : 0 < δ) :
    MeasurableSet {p | (n : ℝ) / δ ≤ priorMgfVal n dec Q p} ∧
      (baseSS'WLaw μ n alg).real {p | (n : ℝ) / δ ≤ priorMgfVal n dec Q p} ≤ δ := by
  have hm_M : Measurable (priorMgfVal n dec Q) := by
    have heq : priorMgfVal n dec Q = fun p ↦ ∑ yHat2n : Fin (2 * n) → Fin C,
        (priorPred2nKernel n dec Q p {yHat2n}).toReal *
          Real.exp (((n : ℝ) * Real.log 2 / 2) *
            (hD (empZeroOneLoss (datasetLabels p.2.1) (secondHalf2n yHat2n))
                (empZeroOneLoss (datasetLabels p.1) (firstHalf2n yHat2n)) -
              hLabelShift (datasetLabels p.1) (datasetLabels p.2.1)
                (firstHalf2n yHat2n) (secondHalf2n yHat2n)
                ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels p.1) (datasetLabels p.2.1)))) := by
      ext p; rw [priorMgfVal, integral_fintype Integrable.of_finite]; rfl
    rw [heq]; refine Finset.measurable_fun_sum Finset.univ fun yHat2n _ ↦ ?_
    exact (Kernel.measurable_coe (priorPred2nKernel n dec Q)
      (MeasurableSet.singleton yHat2n)).ennreal_toReal.mul
      (measurable_priorMgfIntegrand.comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk measurable_const))
  refine ⟨measurableSet_Ici.preimage hm_M, ?_⟩
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hthresh : 0 < (n : ℝ) / δ := div_pos hn_pos hδ
  have hint_M : Integrable (priorMgfVal n dec Q) (baseSS'WLaw μ n alg) :=
    Integrable.of_mem_Icc 0 n hm_M.aemeasurable (Filter.Eventually.of_forall fun p ↦
      ⟨integral_nonneg fun _ ↦ (Real.exp_pos _).le, prior_mgf_le_n hn dec Q hQ p.1 p.2.1 p.2.2⟩)
  have hmarkov : ((n : ℝ) / δ) *
      (baseSS'WLaw μ n alg).real {p | (n : ℝ) / δ ≤ priorMgfVal n dec Q p} ≤ n :=
    (mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      hint_M ((n : ℝ) / δ)).trans
      ((integral_mono hint_M (integrable_const (n : ℝ)) fun p ↦
        prior_mgf_le_n hn dec Q hQ p.1 p.2.1 p.2.2).trans_eq
        (by simp only [integral_const, probReal_univ, one_smul]))
  exact (le_div_iff₀' hthresh).mpr hmarkov |>.trans_eq
    (by have := hn_pos.ne'; have := hδ.ne'; field_simp)

/-- Unconditional extended-nonnegative high-probability tail generalization bound: for $n \ge 3$,
any symmetric prior $\mathbf{Q}$, and any $\delta > 0$, the empirical-ghost $h_D$ divergence bound
holds with probability at least $1 - \delta$ over $(S, S', W)$. -/
theorem generalization_tail_hD_ennreal (hn : 3 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc]
    [IsMarkovKernel dec] [IsMarkovKernel Q]
    (hQ : IsSymmetricPrior Q) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (baseSS'WLaw μ n alg).real
      {p | ENNReal.ofReal (hD (empRisk enc dec p.2.1 p.2.2) (empRisk enc dec p.1 p.2.2)) ≤
        ENNReal.ofReal (2 / Real.log 2) *
          ((klDiv (latent2nKernel n enc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
              (Q (p.1, p.2.1, p.2.2.1)) + ENNReal.ofReal (Real.log (n / δ))) / n) +
        ENNReal.ofReal (condLabelShift n enc dec p.1 p.2.1 p.2.2)} := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact (sub_nonpos.mpr hδ1).trans measureReal_nonneg
  obtain ⟨hm_bad, hprob_bad⟩ := measureReal_mgf_ge_le hn μ alg dec Q hQ hδ
  set ν := baseSS'WLaw μ n alg
  have hsub : {p | (n : ℝ) / δ ≤ priorMgfVal n dec Q p}ᶜ ⊆
      {p | ENNReal.ofReal (hD (empRisk enc dec p.2.1 p.2.2) (empRisk enc dec p.1 p.2.2)) ≤
        ENNReal.ofReal (2 / Real.log 2) *
          ((klDiv (latent2nKernel n enc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
              (Q (p.1, p.2.1, p.2.2.1)) + ENNReal.ofReal (Real.log (n / δ))) / n) +
        ENNReal.ofReal (condLabelShift n enc dec p.1 p.2.1 p.2.2)} := by
    intro p hp
    simp only [Set.mem_compl_iff, Set.mem_ofPred, not_le] at hp ⊢
    by_cases hkl :
        klDiv (latent2nKernel n enc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
          (Q (p.1, p.2.1, p.2.2.1)) = ⊤
    · have hc0 : ENNReal.ofReal (2 / Real.log 2) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (div_pos zero_lt_two log_two_pos)).ne'
      rw [hkl, top_add, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n),
        ENNReal.mul_top hc0, top_add]
      exact le_top
    · have hreal := pointwise_tail_of_mgf_le hn enc dec Q p.1 p.2.1 p.2.2 hkl hp.le
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_nn : 0 ≤ Real.log (n / δ) := Real.log_nonneg
        ((one_le_div hδ).mpr (hδ1.le.trans (by exact_mod_cast (by omega : 1 ≤ n))))
      have hkl_nn : 0 ≤ (klDiv (latent2nKernel n enc
          (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
          (Q (p.1, p.2.1, p.2.2.1))).toReal := ENNReal.toReal_nonneg
      have hcond_nn := condLabelShift_nonneg n enc dec p.1 p.2.1 p.2.2
      have hc_nn : 0 ≤ 2 / Real.log 2 := div_nonneg zero_le_two log_two_pos.le
      refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
      rw [ENNReal.ofReal_add (mul_nonneg hc_nn (div_nonneg (add_nonneg hkl_nn hlog_nn) hn_pos.le))
          hcond_nn, ENNReal.ofReal_mul hc_nn, ENNReal.ofReal_div_of_pos hn_pos,
        ENNReal.ofReal_add hkl_nn hlog_nn, ENNReal.ofReal_toReal hkl, ENNReal.ofReal_natCast]
  have hmono : ν.real _ ≤ ν.real _ := ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub)
  rw [measureReal_compl hm_bad, probReal_univ] at hmono; linarith

/-- Real-valued high-probability tail generalization bound when the conditional latent KL divergence
is almost surely finite under `baseSS'WLaw`. -/
theorem generalization_tail_hD (hn : 3 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc]
    [IsMarkovKernel dec] [IsMarkovKernel Q] (hQ : IsSymmetricPrior Q)
    (hKL : ∀ᵐ p ∂(baseSS'WLaw μ n alg),
      klDiv (latent2nKernel n enc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
        (Q (p.1, p.2.1, p.2.2.1)) ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (baseSS'WLaw μ n alg).real
      {p | hD (empRisk enc dec p.2.1 p.2.2) (empRisk enc dec p.1 p.2.2) ≤
        (2 / Real.log 2) *
          (((klDiv (latent2nKernel n enc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
              (Q (p.1, p.2.1, p.2.2.1))).toReal + Real.log (n / δ)) / n) +
        condLabelShift n enc dec p.1 p.2.1 p.2.2} := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact (sub_nonpos.mpr hδ1).trans measureReal_nonneg
  obtain ⟨hm_bad, hprob_bad⟩ := measureReal_mgf_ge_le hn μ alg dec Q hQ hδ
  set ν := baseSS'WLaw μ n alg
  obtain ⟨N₀, hN₀_sub, hm_N₀, hN₀_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hKL)
  let bad' := {p | (n : ℝ) / δ ≤ priorMgfVal n dec Q p} ∪ N₀
  have hbad'_real : ν.real bad' ≤ δ :=
    (ENNReal.toReal_mono (measure_ne_top ν _)
      ((measure_union_le _ _).trans_eq (by rw [hN₀_zero, add_zero]))).trans hprob_bad
  have hsub : bad'ᶜ ⊆
      {p | hD (empRisk enc dec p.2.1 p.2.2) (empRisk enc dec p.1 p.2.2) ≤
        (2 / Real.log 2) *
          (((klDiv (latent2nKernel n enc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
              (Q (p.1, p.2.1, p.2.2.1))).toReal + Real.log (n / δ)) / n) +
        condLabelShift n enc dec p.1 p.2.1 p.2.2} := by
    intro p hp
    simp only [bad', Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_ofPred, not_le] at hp
    have hfin : klDiv (latent2nKernel n enc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
        (Q (p.1, p.2.1, p.2.2.1)) ≠ ⊤ := fun htop ↦ hp.2 (hN₀_sub (by simpa using htop))
    exact pointwise_tail_of_mgf_le hn enc dec Q p.1 p.2.1 p.2.2 hfin hp.1.le
  have hmono : ν.real bad'ᶜ ≤ ν.real _ :=
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub)
  rw [measureReal_compl (hm_bad.union hm_N₀), probReal_univ] at hmono; linarith

/-- Specialization of `generalization_tail_hD_ennreal` to sample sizes $n \ge 10$. -/
theorem generalization_tail_hD_ennreal_of_ten_le (hn : 10 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc]
    [IsMarkovKernel dec] [IsMarkovKernel Q] (hQ : IsSymmetricPrior Q) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (baseSS'WLaw μ n alg).real
      {p | ENNReal.ofReal (hD (empRisk enc dec p.2.1 p.2.2) (empRisk enc dec p.1 p.2.2)) ≤
        ENNReal.ofReal (2 / Real.log 2) *
          ((klDiv (latent2nKernel n enc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
              (Q (p.1, p.2.1, p.2.2.1)) + ENNReal.ofReal (Real.log (n / δ))) / n) +
        ENNReal.ofReal (condLabelShift n enc dec p.1 p.2.1 p.2.2)} :=
  generalization_tail_hD_ennreal (by omega) μ alg enc dec Q hQ hδ

/-- Specialization of `generalization_tail_hD` to sample sizes $n \ge 10$. -/
theorem generalization_tail_hD_of_ten_le (hn : 10 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel enc]
    [IsMarkovKernel dec] [IsMarkovKernel Q] (hQ : IsSymmetricPrior Q)
    (hKL : ∀ᵐ p ∂(baseSS'WLaw μ n alg),
      klDiv (latent2nKernel n enc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
        (Q (p.1, p.2.1, p.2.2.1)) ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ (baseSS'WLaw μ n alg).real
      {p | hD (empRisk enc dec p.2.1 p.2.2) (empRisk enc dec p.1 p.2.2) ≤
        (2 / Real.log 2) *
          (((klDiv (latent2nKernel n enc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
              (Q (p.1, p.2.1, p.2.2.1))).toReal + Real.log (n / δ)) / n) +
        condLabelShift n enc dec p.1 p.2.1 p.2.2} :=
  generalization_tail_hD (by omega) μ alg enc dec Q hQ hKL hδ

end TailBound

end Papers.arxiv_2502_15540
