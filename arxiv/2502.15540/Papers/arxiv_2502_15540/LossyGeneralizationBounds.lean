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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2502_15540.GeneralizationBounds
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Lossy Generalization Bounds, Gaussian Mixture Witness, and Unscaled Counterexamples

This module formalizes lossy generalization bounds via quantized encoders $\hat{W}_e$ in both
$h_D^{-1}$ and square-root forms, together with an intended-domain continuous-feature Gaussian
mixture non-vacuity witness and continuous-feature counterexamples refuting the unscaled $h_D$
in-expectation and tail generalization bounds at $n = 10$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_15540.quantizedAlg`, `lossy_generalization_hDInv`,
  `lossy_generalization_of_realizable`, `lossy_generalization_sqrt_hD`: quantized learning
  algorithm kernel and lossy generalization bounds under distortion $\varepsilon$.
* `Papers.arxiv_2502_15540.exists_gaussian_mixture_nonvacuous`: intended-domain Gaussian
  mixture witness satisfying all hypotheses of the in-expectation and tail bounds simultaneously
  with finite $\mathrm{MDL}$.
* `Papers.arxiv_2502_15540.unscaled_generalization_exp_hD_false_at_ten`,
  `unscaled_generalization_tail_hD_false_at_ten`: continuous-feature counterexamples at $n = 10$
  refuting the unscaled $h_D$ bounds lacking the $2 / \ln 2$ conversion factor.

## Source correspondence

* `arXiv:2502.15540v2`, Section 3.3 and
  Appendix A: lossy generalization bounds via quantized encoders
  under a distortion constraint $\varepsilon$ in $h_D^{-1}$ and square-root forms.
* `arXiv:2502.15540v2`, Section 3.1 and Section 3.2: base-$2$ vs. nat scaling counterexamples.

## Formalization Notes

* As noted in `GeneralizationBounds.lean`, Theorem 1, Theorem 2, and Appendix A omit
  the bit-to-nat conversion factor $2 / \ln 2$ multiplying $(\mathrm{MDL}(\mathbf{Q}) + \ln n) / n$
  and $(D_{\mathrm{KL}} + \ln(n / \delta)) / n$. `unscaled_generalization_exp_hD_false_at_ten`
  and `unscaled_generalization_tail_hD_false_at_ten` refute both unscaled statements at $n = 10$
  on continuous Gaussian features.
-/

public section

namespace Papers.arxiv_2502_15540

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-! ### 1. Lossy Generalization Bounds via Quantized Encoders -/

section LossyBounds

variable {X U We Wd : Type*} [MeasurableSpace X] [MeasurableSpace U]
  [MeasurableSpace We] [MeasurableSpace Wd] {C n : ℕ}

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- Quantized learning algorithm kernel producing $(\hat{W}_e, W_d)$ where $(W_e, W_d) \sim
\mathrm{alg}(S)$ and $\hat{W}_e \sim \mathrm{qEnc}(S, W)$. -/
noncomputable def quantizedAlg (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (qEnc : Kernel ((Fin n → X × Fin C) × (We × Wd)) We) :
    Kernel (Fin n → X × Fin C) (We × Wd) :=
  (alg ⊗ₖ qEnc).map (fun p ↦ (p.2, p.1.2))

/-- Unfolding identity for `quantizedAlg`. -/
theorem quantizedAlg_def (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (qEnc : Kernel ((Fin n → X × Fin C) × (We × Wd)) We) :
    quantizedAlg alg qEnc = (alg ⊗ₖ qEnc).map (fun p ↦ (p.2, p.1.2)) := by rfl

/-- When `alg` and `qEnc` are Markov kernels, `quantizedAlg alg qEnc` is a Markov kernel. -/
instance instIsMarkovKernelQuantizedAlg (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (qEnc : Kernel ((Fin n → X × Fin C) × (We × Wd)) We)
    [IsMarkovKernel alg] [IsMarkovKernel qEnc] :
    IsMarkovKernel (quantizedAlg alg qEnc) := by
  rw [quantizedAlg_def]; exact Kernel.IsMarkovKernel.map (alg ⊗ₖ qEnc) (by fun_prop)

private theorem integrable_genError_comp {α : Type*} [MeasurableSpace α]
    (μ : Measure (X × Fin C)) (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel enc] [IsMarkovKernel dec]
    (ν : Measure α) [IsProbabilityMeasure ν]
    {g : α → (Fin n → X × Fin C) × (We × Wd)} (hg : Measurable g) :
    Integrable (fun a ↦ genError μ enc dec (g a).1 (g a).2) ν :=
  Integrable.of_mem_Icc (-1) 1 ((measurable_genError μ enc dec).comp hg).aemeasurable
    (Filter.Eventually.of_forall fun a ↦ by
      rw [genError_def]
      exact ⟨by linarith [popRisk_nonneg μ enc dec (g a).2, empRisk_le_one enc dec (g a).1 (g a).2],
        by linarith [popRisk_le_one μ enc dec (g a).2, empRisk_nonneg enc dec (g a).1 (g a).2]⟩)

private theorem integral_genError_quantizedAlg (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (qEnc : Kernel ((Fin n → X × Fin C) × (We × Wd)) We)
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel qEnc]
    [IsMarkovKernel enc] [IsMarkovKernel dec] :
    ∫ q, genError μ enc dec q.1.1 (q.2, q.1.2.2) ∂((sampleLaw μ n ⊗ₘ alg) ⊗ₘ qEnc) =
      ∫ sw, genError μ enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ quantizedAlg alg qEnc) := by
  let φ : (((Fin n → X × Fin C) × (We × Wd)) × We) → (Fin n → X × Fin C) × (We × Wd) :=
    fun q ↦ (q.1.1, (q.2, q.1.2.2))
  have hm_φ : Measurable φ := by unfold φ; fun_prop
  have hrhs : Integrable (fun sw : (Fin n → X × Fin C) × (We × Wd) ↦ genError μ enc dec sw.1 sw.2)
      (sampleLaw μ n ⊗ₘ quantizedAlg alg qEnc) :=
    integrable_genError_comp μ enc dec _ (g := fun sw ↦ sw) measurable_id
  rw [Measure.integral_compProd (integrable_genError_comp μ enc dec _ hm_φ),
    Measure.integral_compProd hrhs]
  have hm_mid : Measurable (fun sw : (Fin n → X × Fin C) × (We × Wd) ↦
      ∫ weHat, genError μ enc dec sw.1 (weHat, sw.2.2) ∂(qEnc sw)) :=
    (StronglyMeasurable.integral_kernel_prod_right' (κ := qEnc)
      ((measurable_genError μ enc dec).comp hm_φ).stronglyMeasurable).measurable
  have hbd_gen : ∀ (s : Fin n → X × Fin C) (w : We × Wd),
      genError μ enc dec s w ∈ Set.Icc (-1 : ℝ) 1 := fun s w ↦ by
    rw [genError_def]
    exact ⟨by linarith [popRisk_nonneg μ enc dec w, empRisk_le_one enc dec s w],
      by linarith [popRisk_le_one μ enc dec w, empRisk_nonneg enc dec s w]⟩
  have hint_mid : Integrable (fun sw : (Fin n → X × Fin C) × (We × Wd) ↦
      ∫ weHat, genError μ enc dec sw.1 (weHat, sw.2.2) ∂(qEnc sw)) (sampleLaw μ n ⊗ₘ alg) :=
    Integrable.of_mem_Icc (-1) 1 hm_mid.aemeasurable (Filter.Eventually.of_forall fun sw ↦ by
      have hi := integrable_genError_comp μ enc dec (qEnc sw)
        (g := fun weHat ↦ (sw.1, (weHat, sw.2.2))) (by fun_prop)
      exact ⟨(by simp : (-1 : ℝ) = ∫ _, (-1 : ℝ) ∂(qEnc sw)).trans_le
        (integral_mono (integrable_const _) hi fun weHat ↦ (hbd_gen sw.1 (weHat, sw.2.2)).1),
        (integral_mono hi (integrable_const (1 : ℝ))
          fun weHat ↦ (hbd_gen sw.1 (weHat, sw.2.2)).2).trans_eq (by simp)⟩)
  rw [Measure.integral_compProd hint_mid]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only; rw [quantizedAlg_def, Kernel.map_apply _ (by fun_prop)]
  have hmap_eq := integral_map (μ := (alg ⊗ₖ qEnc) s)
    (by fun_prop : Measurable fun p : (We × Wd) × We ↦ (p.2, p.1.2)).aemeasurable
    (f := fun b : We × Wd ↦ genError μ enc dec s b)
    (((measurable_genError μ enc dec).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  rw [hmap_eq, Kernel.compProd_apply_eq_compProd_sectR,
    Measure.integral_compProd (integrable_genError_comp μ enc dec _
      (g := fun p : (We × Wd) × We ↦ (s, (p.2, p.1.2))) (by fun_prop))]; rfl

private theorem integral_genError_le_quantized_add (μ : Measure (X × Fin C)) (n : ℕ)
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (qEnc : Kernel ((Fin n → X × Fin C) × (We × Wd)) We)
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel qEnc]
    [IsMarkovKernel enc] [IsMarkovKernel dec] {ε : ℝ}
    (hDist : ∫ q, (genError μ enc dec q.1.1 q.1.2 - genError μ enc dec q.1.1 (q.2, q.1.2.2))
        ∂((sampleLaw μ n ⊗ₘ alg) ⊗ₘ qEnc) ≤ ε) :
    ∫ sw, genError μ enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ alg) ≤
      ∫ sw, genError μ enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ quantizedAlg alg qEnc) + ε := by
  have hint1 := integrable_genError_comp μ enc dec ((sampleLaw μ n ⊗ₘ alg) ⊗ₘ qEnc)
    (g := fun q ↦ q.1) measurable_fst
  have hint2 := integrable_genError_comp μ enc dec ((sampleLaw μ n ⊗ₘ alg) ⊗ₘ qEnc)
    (g := fun q ↦ (q.1.1, (q.2, q.1.2.2))) (by fun_prop)
  have hsub := integral_sub hint1 hint2
  have hfst_eq : ∫ q, genError μ enc dec q.1.1 q.1.2 ∂((sampleLaw μ n ⊗ₘ alg) ⊗ₘ qEnc) =
      ∫ sw, genError μ enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ alg) := by
    rw [Measure.integral_compProd hint1]; simp
  have hsnd_eq := integral_genError_quantizedAlg μ n alg qEnc enc dec
  linarith

/-- Lossy $h_D^{-1}$ generalization bound: for $n \ge 3$, symmetric $\mathbf{Q}$, finite quantized
$\mathrm{MDL}(\mathbf{Q})$, and expected generalization distortion at most $\varepsilon$, the
expected generalization error is bounded by
$h_D^{-1}(\min(2, \Delta) \mid \hat{L}) - \hat{L} + \varepsilon$. -/
theorem lossy_generalization_hDInv (hn : 3 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (qEnc : Kernel ((Fin n → X × Fin C) × (We × Wd)) We)
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel qEnc]
    [IsMarkovKernel enc] [IsMarkovKernel dec] [IsMarkovKernel Q] (hQ : IsSymmetricPrior Q)
    (hMDL : mdlENNReal μ n (quantizedAlg alg qEnc) enc Q ≠ ⊤) {ε : ℝ}
    (hDist : ∫ q, (genError μ enc dec q.1.1 q.1.2 - genError μ enc dec q.1.1 (q.2, q.1.2.2))
        ∂((sampleLaw μ n ⊗ₘ alg) ⊗ₘ qEnc) ≤ ε) :
    let Δ := (2 / Real.log 2) * ((mdl μ n (quantizedAlg alg qEnc) enc Q + Real.log n) / n) +
      empLabelDiffResidual μ n (quantizedAlg alg qEnc) enc dec
    let Lhat := ∫ sw, empRisk enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ quantizedAlg alg qEnc)
    ∫ sw, genError μ enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ alg) ≤
      hDInv (min 2 Δ) Lhat - Lhat + ε := by
  intro Δ Lhat
  set qAlg := quantizedAlg alg qEnc
  set Lpop := ∫ sw, popRisk μ enc dec sw.2 ∂(sampleLaw μ n ⊗ₘ qAlg)
  have hhD_le : hD Lpop Lhat ≤ Δ :=
    (hD_expected_risks_le_integral_predLawP1 (by omega) μ qAlg enc dec).trans
      (generalization_exp_hD hn μ qAlg enc dec Q hQ hMDL)
  have hLpop_le := le_hDInv_min_two (integral_popRisk_mem_Icc μ n qAlg enc dec)
    (integral_empRisk_mem_Icc μ n qAlg enc dec) hhD_le
  have hgen_q : ∫ sw, genError μ enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ qAlg) ≤
      hDInv (min 2 Δ) Lhat - Lhat := by rw [integral_genError_eq_sub]; linarith
  exact (integral_genError_le_quantized_add μ n alg qEnc enc dec hDist).trans (by linarith)

/-- Realizable lossy generalization corollary: when the quantized model achieves zero expected
empirical risk, expected generalization error is at most $\min(2, \Delta) + \varepsilon$. -/
theorem lossy_generalization_of_realizable (hn : 3 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (qEnc : Kernel ((Fin n → X × Fin C) × (We × Wd)) We)
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel qEnc]
    [IsMarkovKernel enc] [IsMarkovKernel dec] [IsMarkovKernel Q] (hQ : IsSymmetricPrior Q)
    (hMDL : mdlENNReal μ n (quantizedAlg alg qEnc) enc Q ≠ ⊤)
    (hReal : ∫ sw, empRisk enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ quantizedAlg alg qEnc) = 0)
    {ε : ℝ}
    (hDist : ∫ q, (genError μ enc dec q.1.1 q.1.2 - genError μ enc dec q.1.1 (q.2, q.1.2.2))
        ∂((sampleLaw μ n ⊗ₘ alg) ⊗ₘ qEnc) ≤ ε) :
    ∫ sw, genError μ enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ alg) ≤
      min 2 ((2 / Real.log 2) * ((mdl μ n (quantizedAlg alg qEnc) enc Q + Real.log n) / n) +
        empLabelDiffResidual μ n (quantizedAlg alg qEnc) enc dec) + ε := by
  have hmain := lossy_generalization_hDInv hn μ alg qEnc enc dec Q hQ hMDL hDist
  dsimp only at hmain; rw [hReal, sub_zero] at hmain
  set Δ := (2 / Real.log 2) * ((mdl μ n (quantizedAlg alg qEnc) enc Q + Real.log n) / n) +
    empLabelDiffResidual μ n (quantizedAlg alg qEnc) enc dec
  have hΔ_nn : 0 ≤ min 2 Δ := le_min zero_le_two (add_nonneg
    (mul_nonneg (div_nonneg zero_le_two log_two_pos.le)
      (div_nonneg (add_nonneg (mdl_nonneg _ _ _ _ _)
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))) (Nat.cast_nonneg n)))
    (empLabelDiffResidual_nonneg _ _ _ _ _))
  have hhDInv0 : hDInv (min 2 Δ) 0 ≤ min 2 Δ := by
    rw [hDInv_def]
    exact csSup_le ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hΔ_nn⟩
      fun x hx ↦ (le_hD_zero hx.1).trans hx.2
  linarith

/-- Lossy square-root generalization bound via a quantized encoder $\hat{W}_e$: under distortion
$\varepsilon$ and $n \ge 3$, expected generalization error is at most
$\sqrt{\frac{2}{\ln 2}\frac{\mathrm{MDL}(\mathbf{Q}_{\mathrm{quant}}) + \ln n}{n} +
\mathrm{empLabelDiffResidual}_{\mathrm{quant}}} + \varepsilon$. -/
theorem lossy_generalization_sqrt_hD (hn : 3 ≤ n) (μ : Measure (X × Fin C))
    (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (qEnc : Kernel ((Fin n → X × Fin C) × (We × Wd)) We)
    (enc : Kernel (X × We) U) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel qEnc]
    [IsMarkovKernel enc] [IsMarkovKernel dec] [IsMarkovKernel Q] (hQ : IsSymmetricPrior Q)
    (hMDL : mdlENNReal μ n (quantizedAlg alg qEnc) enc Q ≠ ⊤) {ε : ℝ}
    (hDist : ∫ q, (genError μ enc dec q.1.1 q.1.2 - genError μ enc dec q.1.1 (q.2, q.1.2.2))
        ∂((sampleLaw μ n ⊗ₘ alg) ⊗ₘ qEnc) ≤ ε) :
    ∫ sw, genError μ enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ alg) ≤
      Real.sqrt ((2 / Real.log 2) * ((mdl μ n (quantizedAlg alg qEnc) enc Q + Real.log n) / n) +
        empLabelDiffResidual μ n (quantizedAlg alg qEnc) enc dec) + ε := by
  set qAlg := quantizedAlg alg qEnc
  have hsq := sq_expected_genError_le hn μ qAlg enc dec Q hQ hMDL
  have hgen_q : ∫ sw, genError μ enc dec sw.1 sw.2 ∂(sampleLaw μ n ⊗ₘ qAlg) ≤
      Real.sqrt ((2 / Real.log 2) * ((mdl μ n qAlg enc Q + Real.log n) / n) +
        empLabelDiffResidual μ n qAlg enc dec) :=
    (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
  exact (integral_genError_le_quantized_add μ n alg qEnc enc dec hDist).trans (by linarith)

end LossyBounds

/-! ### 2. Intended-Domain Non-Vacuity Witness and Counterexamples to Unscaled Bounds -/

section NonVacuityAndCounterexamples

private noncomputable def piConstKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    (d : ℕ) → Kernel α β → Kernel α (Fin d → β)
  | 0, _ => Kernel.deterministic (fun _ ↦ Fin.elim0) (by fun_prop)
  | d + 1, κ => (κ ×ₖ piConstKernel d κ).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ β) 0).symm

private theorem isMarkovKernel_piConstKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ (d : ℕ) (κ : Kernel α β) [IsMarkovKernel κ], IsMarkovKernel (piConstKernel d κ)
  | 0, _, _ => by unfold piConstKernel; infer_instance
  | d + 1, κ, _ => by
      have := isMarkovKernel_piConstKernel d κ; unfold piConstKernel
      exact Kernel.IsMarkovKernel.map _
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ β) 0).symm.measurable

private theorem piConstKernel_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ (d : ℕ) (κ : Kernel α β) [IsMarkovKernel κ] (a : α),
      piConstKernel d κ a = Measure.pi (fun _ : Fin d ↦ κ a)
  | 0, κ, _, a => by
      simp only [piConstKernel, Kernel.deterministic_apply]
      exact (Measure.pi_of_empty (fun _ : Fin 0 ↦ κ a) Fin.elim0).symm
  | d + 1, κ, _, a => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ β) 0
      have := isMarkovKernel_piConstKernel d κ; simp only [piConstKernel]
      rw [Kernel.map_apply _ e.symm.measurable, Kernel.prod_apply, piConstKernel_apply d κ a]
      have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ κ a) 0
      rw [← hmp.map_eq, Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self,
        Measure.map_id]

private theorem isProbabilityMeasure_half_mix {α : Type*} [MeasurableSpace α]
    (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0) • μ₁ + (2⁻¹ : ℝ≥0) • μ₂) :=
  ⟨by simp only [add_apply, smul_apply, measure_univ, mul_one,
      ENNReal.smul_def, smul_eq_mul, ← ENNReal.coe_add]; norm_num⟩

/-- Non-vacuity witness on genuine continuous features $X = \mathbb{R}$ and $d$-dimensional latent
space $U = \mathrm{Fin}\,d \to \mathbb{R}$ ($d > 0$, $n \ge 10$, $C = 2$) with a stochastic
Gaussian encoder and per-label $2$-component Gaussian mixture prior satisfying all hypotheses of
the in-expectation and tail generalization bounds simultaneously with finite $\mathrm{MDL}$. -/
theorem exists_gaussian_mixture_nonvacuous {d n : ℕ} (_hd : 0 < d) (_hn : 10 ≤ n) :
    ∃ (μ : Measure (ℝ × Fin 2)) (alg : Kernel (Fin n → ℝ × Fin 2) (ℝ × ℝ))
      (enc : Kernel (ℝ × ℝ) (Fin d → ℝ)) (dec : Kernel ((Fin d → ℝ) × ℝ) (Fin 2))
      (Q : Kernel ((Fin n → ℝ × Fin 2) × (Fin n → ℝ × Fin 2) × ℝ) (Fin (2 * n) → Fin d → ℝ)),
      IsProbabilityMeasure μ ∧ IsMarkovKernel alg ∧ IsMarkovKernel enc ∧
      IsMarkovKernel dec ∧ IsMarkovKernel Q ∧ IsSymmetricPrior Q ∧
      mdlENNReal μ n alg enc Q < ⊤ ∧
      (∀ᵐ p ∂(baseSS'WLaw μ n alg),
        klDiv (latent2nKernel n enc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
          (Q (p.1, p.2.1, p.2.2.1)) ≠ ⊤) := by
  classical
  let yLaw : Measure (Fin 2) := (2⁻¹ : ℝ≥0) • Measure.dirac 0 + (2⁻¹ : ℝ≥0) • Measure.dirac 1
  have hy_prob : IsProbabilityMeasure yLaw := isProbabilityMeasure_half_mix _ _
  let μ : Measure (ℝ × Fin 2) := (gaussianReal 0 1).prod yLaw
  let alg : Kernel (Fin n → ℝ × Fin 2) (ℝ × ℝ) :=
    Kernel.deterministic (fun s ↦ ((∑ i : Fin n, (s i).1) / n, 0)) (by fun_prop)
  let enc1 : Kernel (ℝ × ℝ) ℝ :=
    (Kernel.const (ℝ × ℝ) (gaussianReal 0 1) ×ₖ
      Kernel.deterministic (fun p : ℝ × ℝ ↦ Real.sin (p.1 + p.2)) (by fun_prop)).map
      (fun q : ℝ × ℝ ↦ q.1 + q.2)
  have henc1_mk : IsMarkovKernel enc1 := Kernel.IsMarkovKernel.map _ (by fun_prop)
  have henc1_apply : ∀ p : ℝ × ℝ, enc1 p = gaussianReal (Real.sin (p.1 + p.2)) 1 := fun p ↦ by
    dsimp [enc1]
    rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.const_apply,
      Kernel.deterministic_apply, Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
    simpa [Function.comp_def] using gaussianReal_map_add_const (μ := 0) (v := 1)
      (Real.sin (p.1 + p.2))
  let enc : Kernel (ℝ × ℝ) (Fin d → ℝ) := piConstKernel d enc1
  have henc_mk : IsMarkovKernel enc := isMarkovKernel_piConstKernel d enc1
  let dec : Kernel ((Fin d → ℝ) × ℝ) (Fin 2) :=
    Kernel.deterministic
      (fun p : (Fin d → ℝ) × ℝ ↦ if 0 ≤ (∑ k : Fin d, p.1 k) + p.2 then 0 else 1)
      (Measurable.ite (measurableSet_Ici.preimage ((Finset.measurable_fun_sum Finset.univ
        fun k _ ↦ (measurable_pi_apply k).comp measurable_fst).add measurable_snd))
        measurable_const measurable_const)
  let G : ℝ → Measure (Fin d → ℝ) := fun m ↦ Measure.pi (fun _ : Fin d ↦ gaussianReal m 1)
  let Qc : Fin 2 → Measure (Fin d → ℝ) := fun c ↦
    (2⁻¹ : ℝ≥0) • G (if c = 0 then -1 else 0) + (2⁻¹ : ℝ≥0) • G (if c = 0 then 0 else 1)
  have hQc_prob : ∀ c, IsProbabilityMeasure (Qc c) := fun _ ↦ isProbabilityMeasure_half_mix _ _
  let Q := liftStronglySymmetricPrior (X := ℝ) (We := ℝ) (perLabelPriorKernel n Qc)
  have hQ_sym : IsSymmetricPrior Q :=
    (isStronglySymmetricPrior_perLabelPriorKernel n Qc).isSymmetricPrior_lift
  have hkl_G : ∀ m₁ m₂ : ℝ, |m₁| ≤ 1 → |m₂| ≤ 1 →
      klDiv (G m₁) (G m₂) ≤ ENNReal.ofReal (2 * (d : ℝ)) := fun m₁ m₂ hm₁ hm₂ ↦ by
    dsimp [G]
    rw [InformationTheory.klDiv_pi_gaussianReal (fun _ : Fin d ↦ m₁) (fun _ : Fin d ↦ m₂)
      (fun _ ↦ one_ne_zero) (fun _ ↦ one_ne_zero)]
    apply ENNReal.ofReal_le_ofReal
    have hsq : (m₁ - m₂) ^ 2 ≤ 4 := by have := abs_le.mp hm₁; have := abs_le.mp hm₂; nlinarith
    simp only [NNReal.coe_one, div_self one_ne_zero, Real.log_one, zero_add, div_one,
      add_sub_cancel_left, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  have hhalf_nn : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  have hkl_pt : ∀ (s s' : Fin n → ℝ × Fin 2) (we : ℝ),
      klDiv (latent2nKernel n enc (datasetFeatures s, datasetFeatures s', we)) (Q (s, s', we)) ≤
        (2 * n : ℝ≥0∞) * ENNReal.ofReal (2 * (d : ℝ)) := fun s s' we ↦ by
    rw [latent2nKernel_apply, liftStronglySymmetricPrior_apply, perLabelPriorKernel_apply,
      InformationTheory.klDiv_pi_eq_sum]
    refine (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal (2 * (d : ℝ))) fun j _ ↦ ?_).trans_eq
      (by simp)
    set mj := Real.sin (concat2n (datasetFeatures s) (datasetFeatures s') j + we)
    have henc_j : enc (concat2n (datasetFeatures s) (datasetFeatures s') j, we) = G mj := by
      dsimp [enc, G]; rw [piConstKernel_apply, henc1_apply]
    rw [henc_j]; dsimp [Qc]
    refine (InformationTheory.klDiv_smul_add_smul_right_le hhalf_nn).trans ?_
    have hb1 := hkl_G mj (if concat2n (datasetLabels s) (datasetLabels s') j = 0 then -1 else 0)
      (Real.abs_sin_le_one _) (by split_ifs <;> norm_num)
    have hb2 := hkl_G mj (if concat2n (datasetLabels s) (datasetLabels s') j = 0 then 0 else 1)
      (Real.abs_sin_le_one _) (by split_ifs <;> norm_num)
    calc ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * _ + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * _
        ≤ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (2 * d) +
            ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (2 * d) := by gcongr
      _ = ENNReal.ofReal (2 * d) := by
          rw [← add_mul, ← ENNReal.coe_add, hhalf_nn, ENNReal.coe_one, one_mul]
  have htop_bound : (2 * n : ℝ≥0∞) * ENNReal.ofReal (2 * (d : ℝ)) < ⊤ :=
    ENNReal.mul_lt_top (by finiteness) ENNReal.ofReal_lt_top
  have hmdl_lt : mdlENNReal μ n alg enc Q < ⊤ := by
    rw [mdlENNReal_def]
    exact (lintegral_mono fun (p : (Fin n → ℝ × Fin 2) × (Fin n → ℝ × Fin 2) × (ℝ × ℝ)) ↦
      hkl_pt p.1 p.2.1 p.2.2.1).trans_lt (by simpa using htop_bound)
  exact ⟨μ, alg, enc, dec, Q, inferInstance, inferInstance, henc_mk, inferInstance, inferInstance,
    hQ_sym, hmdl_lt, Filter.Eventually.of_forall fun p ↦
      ((hkl_pt p.1 p.2.1 p.2.2.1).trans_lt htop_bound).ne⟩

private theorem log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  rw [Real.log_lt_iff_lt_exp zero_lt_two]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, div_one, zero_add] at h
  linarith [show (2 : ℝ) < 1 + (3 / 4) ^ 1 / 1 + (3 / 4) ^ 2 / ↑(2 * 1) by norm_num]

private noncomputable def cePplus : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
private noncomputable def cePminus : Measure ℝ := volume.restrict (Set.Icc (2 : ℝ) 3)

private instance instIsProbabilityMeasureCePplus : IsProbabilityMeasure cePplus :=
  ⟨by rw [cePplus, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

private instance instIsProbabilityMeasureCePminus : IsProbabilityMeasure cePminus :=
  ⟨by rw [cePminus, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

private noncomputable def ceQ0 : Measure ℝ := (2⁻¹ : ℝ≥0) • cePplus + (2⁻¹ : ℝ≥0) • cePminus

private instance instIsProbabilityMeasureCeQ0 : IsProbabilityMeasure ceQ0 :=
  isProbabilityMeasure_half_mix cePplus cePminus

private noncomputable def ceBoolKernel : Kernel Bool ℝ where
  toFun b := if b then cePplus else cePminus
  measurable' := Measurable.of_discrete

private instance instIsMarkovKernelCeBoolKernel : IsMarkovKernel ceBoolKernel :=
  ⟨fun b ↦ by cases b; exacts [instIsProbabilityMeasureCePminus, instIsProbabilityMeasureCePplus]⟩

private theorem klDiv_ceBoolKernel_le (b : Bool) :
    klDiv (ceBoolKernel b) ceQ0 ≤ ENNReal.ofReal (Real.log 2) := by
  let mBool : Measure Bool := (2⁻¹ : ℝ≥0) • Measure.dirac true + (2⁻¹ : ℝ≥0) • Measure.dirac false
  have hm_prob : IsProbabilityMeasure mBool := isProbabilityMeasure_half_mix _ _
  have hbind_b : (Measure.dirac b).bind ceBoolKernel = ceBoolKernel b :=
    Measure.dirac_bind (Kernel.measurable ceBoolKernel) b
  have hbind_m : mBool.bind ceBoolKernel = ceQ0 := by
    ext A hA
    rw [Measure.bind_apply hA (Kernel.measurable ceBoolKernel).aemeasurable]
    simp [mBool, ceQ0, lintegral_smul_measure, ceBoolKernel, ENNReal.smul_def]
  rw [← hbind_b, ← hbind_m]
  have hdp := InformationTheory.klDiv_comp_le_klDiv_add_lintegral
    (μ := Measure.dirac b) (ν := mBool) (κ := ceBoolKernel) (η := ceBoolKernel)
  simp only [klDiv_self, lintegral_zero, add_zero] at hdp
  refine hdp.trans_eq ?_
  cases b
  · dsimp [mBool]; rw [add_comm]
    exact InformationTheory.klDiv_dirac_midpoint_of_ne Bool.false_ne_true
  · exact InformationTheory.klDiv_dirac_midpoint_of_ne Bool.false_ne_true.symm

private def ceHitSet : Set (ℝ × (Fin 10 → ℝ)) := ⋃ i : Fin 10, {p | p.1 = p.2 i}

private theorem measurableSet_ceHitSet : MeasurableSet ceHitSet :=
  MeasurableSet.iUnion fun i ↦
    measurableSet_eq_fun measurable_fst ((measurable_pi_apply i).comp measurable_snd)

private noncomputable def ceHitFun (p : ℝ × (Fin 10 → ℝ)) : Bool :=
  @ite _ (p ∈ ceHitSet) (Classical.propDecidable _) true false

private theorem measurable_ceHitFun : Measurable ceHitFun :=
  Measurable.ite measurableSet_ceHitSet measurable_const measurable_const

private noncomputable def ceDataLaw : Measure (ℝ × Fin 2) :=
  (gaussianReal 0 1).prod (Measure.dirac 0)

private instance instIsProbabilityMeasureCeDataLaw : IsProbabilityMeasure ceDataLaw := by
  unfold ceDataLaw; infer_instance

private noncomputable def ceAlg : Kernel (Fin 10 → ℝ × Fin 2) ((Fin 10 → ℝ) × Unit) :=
  Kernel.deterministic (fun s ↦ (datasetFeatures s, ())) (by fun_prop)

private instance instIsMarkovKernelCeAlg : IsMarkovKernel ceAlg := by unfold ceAlg; infer_instance

private noncomputable def ceEnc : Kernel (ℝ × (Fin 10 → ℝ)) ℝ :=
  ceBoolKernel.comap ceHitFun measurable_ceHitFun

private instance instIsMarkovKernelCeEnc : IsMarkovKernel ceEnc := by unfold ceEnc; infer_instance

private noncomputable def ceDec : Kernel (ℝ × Unit) (Fin 2) :=
  Kernel.deterministic
    (fun p ↦ @ite _ (p.1 ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _) 0 1)
    (Measurable.ite (measurableSet_Icc.preimage measurable_fst) measurable_const measurable_const)

private instance instIsMarkovKernelCeDec : IsMarkovKernel ceDec := by unfold ceDec; infer_instance

private noncomputable def cePrior :
    Kernel ((Fin 10 → ℝ × Fin 2) × (Fin 10 → ℝ × Fin 2) × (Fin 10 → ℝ)) (Fin 20 → ℝ) :=
  liftStronglySymmetricPrior (X := ℝ) (We := Fin 10 → ℝ)
    (perLabelPriorKernel 10 (fun _ : Fin 2 ↦ ceQ0))

private instance instIsMarkovKernelCePrior : IsMarkovKernel cePrior := by
  unfold cePrior; infer_instance

private theorem isSymmetricPrior_cePrior : IsSymmetricPrior cePrior :=
  (isStronglySymmetricPrior_perLabelPriorKernel 10 _).isSymmetricPrior_lift

private theorem klDiv_cePrior_le (s s' : Fin 10 → ℝ × Fin 2) (we : Fin 10 → ℝ) :
    klDiv (latent2nKernel 10 ceEnc (datasetFeatures s, datasetFeatures s', we))
      (cePrior (s, s', we)) ≤ ENNReal.ofReal (20 * Real.log 2) := by
  rw [latent2nKernel_apply, cePrior, liftStronglySymmetricPrior_apply, perLabelPriorKernel_apply,
    InformationTheory.klDiv_pi_eq_sum]
  refine (Finset.sum_le_sum fun _ _ ↦ klDiv_ceBoolKernel_le _).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (by norm_num)]; norm_num

private abbrev CeTriple := (Fin 10 → ℝ × Fin 2) × (Fin 10 → ℝ × Fin 2) × ((Fin 10 → ℝ) × Unit)

private theorem ce_ae_risks_and_labels :
    ∀ᵐ p ∂(baseSS'WLaw ceDataLaw 10 ceAlg),
      empRisk ceEnc ceDec p.1 p.2.2 = 0 ∧ empRisk ceEnc ceDec p.2.1 p.2.2 = 1 ∧
      datasetLabels p.1 = (fun _ ↦ 0) ∧ datasetLabels p.2.1 = (fun _ ↦ 0) := by
  classical
  have hloss_hit : ∀ (x : ℝ) (we : Fin 10 → ℝ), (∃ k : Fin 10, x = we k) →
      sampleLoss ceEnc ceDec (x, 0) (we, ()) = 0 := fun x we hhit ↦ by
    have hp : (x, we) ∈ ceHitSet := Set.mem_iUnion.mpr ⟨hhit.choose, hhit.choose_spec⟩
    have henc : ceEnc (x, we) = cePplus := by simp [ceEnc, ceHitFun, hp, ceBoolKernel]
    rw [sampleLoss_eq_iterated_integral, henc, cePplus]
    refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ))
      ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ ?_)).trans (by simp)
    dsimp only; rw [ceDec, Kernel.deterministic_apply, integral_dirac]; simp [hu]
  have hloss_miss : ∀ (x : ℝ) (we : Fin 10 → ℝ), (∀ k : Fin 10, x ≠ we k) →
      sampleLoss ceEnc ceDec (x, 0) (we, ()) = 1 := fun x we hmiss ↦ by
    have hp : (x, we) ∉ ceHitSet := fun h ↦ by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h; exact hmiss k hk
    have henc : ceEnc (x, we) = cePminus := by simp [ceEnc, ceHitFun, hp, ceBoolKernel]
    rw [sampleLoss_eq_iterated_integral, henc, cePminus]
    refine (integral_congr_ae (g := fun _ ↦ (1 : ℝ))
      ((ae_restrict_mem measurableSet_Icc).mono fun u hu ↦ ?_)).trans
      (by rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num)
    have hnot : u ∉ Set.Icc (0 : ℝ) 1 := fun h01 ↦ by linarith [hu.1, h01.2]
    dsimp only; rw [ceDec, Kernel.deterministic_apply, integral_dirac]; simp [hnot]
  have hlabel_ae : ∀ᵐ s ∂(sampleLaw ceDataLaw 10), ∀ i : Fin 10, (s i).2 = 0 := by
    rw [ae_all_iff]; intro i; rw [ae_iff, sampleLaw_def]
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin 10 ↦ ceDataLaw) i
    have hm_set : MeasurableSet {z : ℝ × Fin 2 | z.2 ≠ 0} :=
      (MeasurableSet.singleton (0 : Fin 2)).compl.preimage measurable_snd
    change (Measure.pi fun _ : Fin 10 ↦ ceDataLaw) ((fun s : Fin 10 → ℝ × Fin 2 ↦ s i) ⁻¹'
      {z : ℝ × Fin 2 | z.2 ≠ 0}) = 0
    rw [← Measure.map_apply (measurable_pi_apply i) hm_set, hmp.map_eq]
    have hprod_eq : {z : ℝ × Fin 2 | z.2 ≠ 0} = Set.univ ×ˢ ({0}ᶜ : Set (Fin 2)) := by ext z; simp
    rw [hprod_eq, ceDataLaw, Measure.prod_prod]; simp
  have hdisj_ae : ∀ s : Fin 10 → ℝ × Fin 2,
      ∀ᵐ s' ∂(sampleLaw ceDataLaw 10), ∀ i j : Fin 10, (s' i).1 ≠ (s j).1 := fun s ↦ by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_iff, sampleLaw_def]
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin 10 ↦ ceDataLaw) i
    have hm_set : MeasurableSet {z : ℝ × Fin 2 | z.1 = (s j).1} :=
      (MeasurableSet.singleton (s j).1).preimage measurable_fst
    change (Measure.pi fun _ : Fin 10 ↦ ceDataLaw) ((fun s' : Fin 10 → ℝ × Fin 2 ↦ s' i) ⁻¹'
      {z : ℝ × Fin 2 | ¬ z.1 ≠ (s j).1}) = 0
    simp only [not_ne_iff]
    rw [← Measure.map_apply (measurable_pi_apply i) hm_set, hmp.map_eq]
    have hprod_eq : {z : ℝ × Fin 2 | z.1 = (s j).1} = ({(s j).1} : Set ℝ) ×ˢ Set.univ := by
      ext z; simp
    rw [hprod_eq, ceDataLaw, Measure.prod_prod, gaussianReal_apply 0 one_ne_zero {(s j).1}]
    have hvol0 : volume.restrict ({(s j).1} : Set ℝ) = 0 := Measure.restrict_eq_zero.mpr (by simp)
    simp [hvol0]
  let Gpred : CeTriple → Prop := fun p ↦ (∀ i, (p.1 i).2 = 0) ∧ (∀ i, (p.2.1 i).2 = 0) ∧
    (∀ i j, (p.2.1 i).1 ≠ (p.1 j).1) ∧ p.2.2 = (datasetFeatures p.1, ())
  have hm_G : MeasurableSet {p : CeTriple | Gpred p} := by
    change MeasurableSet {p : CeTriple | (∀ i, (p.1 i).2 = 0) ∧ (∀ i, (p.2.1 i).2 = 0) ∧
      (∀ i j, (p.2.1 i).1 ≠ (p.1 j).1) ∧ p.2.2 = (datasetFeatures p.1, ())}
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine (MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
        (f := fun p : CeTriple ↦ (p.1 i).2) (by fun_prop)
        (measurable_const (a := (0 : Fin 2)))).inter ?_
    refine (MeasurableSet.iInter fun i ↦ measurableSet_eq_fun
        (f := fun p : CeTriple ↦ (p.2.1 i).2) (by fun_prop)
        (measurable_const (a := (0 : Fin 2)))).inter ?_
    refine (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_).inter
      (measurableSet_eq_fun (f := fun p : CeTriple ↦ p.2.2)
        (g := fun p : CeTriple ↦ (datasetFeatures p.1, ())) (by fun_prop) (by fun_prop))
    exact (measurableSet_eq_fun (f := fun p : CeTriple ↦ (p.2.1 i).1)
      (g := fun p : CeTriple ↦ (p.1 j).1) (by fun_prop) (by fun_prop)).compl
  have hG_ae : ∀ᵐ p ∂(baseSS'WLaw ceDataLaw 10 ceAlg), Gpred p := by
    rw [baseSS'WLaw_def, Measure.ae_compProd_iff hm_G]
    filter_upwards [hlabel_ae] with s hs
    rw [Kernel.prod_apply, Kernel.const_apply, ceAlg, Kernel.deterministic_apply]
    have hae_prod : ∀ᵐ q ∂((sampleLaw ceDataLaw 10).prod (Measure.dirac (datasetFeatures s, ()))),
        ((∀ i, (q.1 i).2 = 0) ∧ (∀ i j, (q.1 i).1 ≠ (s j).1)) ∧ q.2 = (datasetFeatures s, ()) :=
      (Measure.quasiMeasurePreserving_fst.ae (hlabel_ae.and (hdisj_ae s))).and
        (Measure.quasiMeasurePreserving_snd.ae (by simp : ∀ᵐ w ∂Measure.dirac
          (datasetFeatures s, ()), w = (datasetFeatures s, ())))
    filter_upwards [hae_prod] with q hq
    exact ⟨hs, hq.1.1, hq.1.2, hq.2⟩
  filter_upwards [hG_ae] with p ⟨hs0, hs'0, hdisj, hw⟩
  refine ⟨?_, ?_, funext fun i ↦ (datasetLabels_apply p.1 i).trans (hs0 i),
    funext fun i ↦ (datasetLabels_apply p.2.1 i).trans (hs'0 i)⟩
  · rw [hw, empRisk_def]
    have h0 : ∀ i : Fin 10, sampleLoss ceEnc ceDec (p.1 i) (datasetFeatures p.1, ()) = 0 :=
      fun i ↦ by
        have hpz : p.1 i = ((p.1 i).1, 0) := Prod.ext rfl (hs0 i)
        rw [hpz]
        exact hloss_hit (p.1 i).1 (datasetFeatures p.1) ⟨i, (datasetFeatures_apply p.1 i).symm⟩
    simp [h0]
  · rw [hw, empRisk_def]
    have h1 : ∀ i : Fin 10, sampleLoss ceEnc ceDec (p.2.1 i) (datasetFeatures p.1, ()) = 1 :=
      fun i ↦ by
        have hpz : p.2.1 i = ((p.2.1 i).1, 0) := Prod.ext rfl (hs'0 i)
        rw [hpz]
        exact hloss_miss (p.2.1 i).1 (datasetFeatures p.1)
          fun k ↦ by rw [datasetFeatures_apply]; exact hdisj i k
    simp [h1]

/-- Genuine continuous-feature counterexample at $n = 10$ ($X = \mathbb{R}$, $U = \mathbb{R}$,
$C = 2$) refuting the unscaled in-expectation $h_D$ generalization bound lacking the $2 / \ln 2$
conversion factor. -/
theorem unscaled_generalization_exp_hD_false_at_ten :
    ∃ (μ : Measure (ℝ × Fin 2)) (alg : Kernel (Fin 10 → ℝ × Fin 2) ((Fin 10 → ℝ) × Unit))
      (enc : Kernel (ℝ × (Fin 10 → ℝ)) ℝ) (dec : Kernel (ℝ × Unit) (Fin 2))
      (Q : Kernel ((Fin 10 → ℝ × Fin 2) × (Fin 10 → ℝ × Fin 2) × (Fin 10 → ℝ)) (Fin 20 → ℝ)),
      IsProbabilityMeasure μ ∧ IsMarkovKernel alg ∧ IsMarkovKernel enc ∧
      IsMarkovKernel dec ∧ IsMarkovKernel Q ∧ IsSymmetricPrior Q ∧
      mdlENNReal μ 10 alg enc Q ≠ ⊤ ∧
      ¬ (∫ q, hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
            (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
          ∂(predLawP1 μ 10 alg enc dec) ≤
        (mdl μ 10 alg enc Q + Real.log (10 : ℝ)) / 10 +
          empLabelDiffResidual μ 10 alg enc dec) := by
  have hae := ce_ae_risks_and_labels
  have hmdl_le :
      mdlENNReal ceDataLaw 10 ceAlg ceEnc cePrior ≤ ENNReal.ofReal (20 * Real.log 2) := by
    rw [mdlENNReal_def]
    exact (lintegral_mono fun (p : CeTriple) ↦ klDiv_cePrior_le p.1 p.2.1 p.2.2.1).trans_eq
      (by simp)
  have hmdl_fin : mdlENNReal ceDataLaw 10 ceAlg ceEnc cePrior ≠ ⊤ :=
    (hmdl_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hmdl_real : mdl ceDataLaw 10 ceAlg ceEnc cePrior ≤ 20 * Real.log 2 := by
    rw [mdl_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmdl_le).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (by norm_num) log_two_pos.le))
  have hres0 : empLabelDiffResidual ceDataLaw 10 ceAlg ceEnc ceDec = 0 := by
    rw [← integral_baseSS'WLaw_condLabelShift]
    refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (hae.mono fun p hp ↦ ?_)).trans (by simp)
    dsimp only; rw [condLabelShift_def, hp.2.2.1, hp.2.2.2]; simp [hLabelShift_def]
  have hpop1 : ∫ sw, popRisk ceDataLaw ceEnc ceDec sw.2 ∂(sampleLaw ceDataLaw 10 ⊗ₘ ceAlg) = 1 := by
    rw [← integral_predLawP1_secondHalf2n (by omega), integral_predLawP1_secondHalf2n_eq_base]
    exact (integral_congr_ae (hae.mono fun p hp ↦ hp.2.1)).trans (by simp)
  have hemp0 : ∫ sw, empRisk ceEnc ceDec sw.1 sw.2 ∂(sampleLaw ceDataLaw 10 ⊗ₘ ceAlg) = 0 := by
    rw [← integral_predLawP1_firstHalf2n, integral_predLawP1_firstHalf2n_eq_base]
    exact (integral_congr_ae (hae.mono fun p hp ↦ hp.1)).trans (by simp)
  have hlhs_ge : 2 ≤ ∫ q, hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
      (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2))
      ∂(predLawP1 ceDataLaw 10 ceAlg ceEnc ceDec) := by
    have hj := hD_expected_risks_le_integral_predLawP1 (by omega) ceDataLaw ceAlg ceEnc ceDec
    rw [hpop1, hemp0, hD_def, binEntropy2_one, binEntropy2_zero, add_zero, binEntropy2_half] at hj
    linarith
  have hlog10 : Real.log (10 : ℝ) < 4 * Real.log 2 :=
    (Real.log_lt_log (by norm_num) (by norm_num : (10 : ℝ) < (2 : ℝ) ^ 4)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  exact ⟨ceDataLaw, ceAlg, ceEnc, ceDec, cePrior, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, isSymmetricPrior_cePrior, hmdl_fin,
    by have := log_two_lt_three_fourths; linarith⟩

/-- Genuine continuous-feature counterexample at $n = 10$ and $\delta = 1 / 2$ ($X = \mathbb{R}$,
$U = \mathbb{R}$, $C = 2$) refuting the unscaled high-probability tail $h_D$ generalization bound
lacking the $2 / \ln 2$ conversion factor. -/
theorem unscaled_generalization_tail_hD_false_at_ten :
    ∃ (μ : Measure (ℝ × Fin 2)) (alg : Kernel (Fin 10 → ℝ × Fin 2) ((Fin 10 → ℝ) × Unit))
      (enc : Kernel (ℝ × (Fin 10 → ℝ)) ℝ) (dec : Kernel (ℝ × Unit) (Fin 2))
      (Q : Kernel ((Fin 10 → ℝ × Fin 2) × (Fin 10 → ℝ × Fin 2) × (Fin 10 → ℝ)) (Fin 20 → ℝ)),
      IsProbabilityMeasure μ ∧ IsMarkovKernel alg ∧ IsMarkovKernel enc ∧
      IsMarkovKernel dec ∧ IsMarkovKernel Q ∧ IsSymmetricPrior Q ∧
      (∀ᵐ p ∂(baseSS'WLaw μ 10 alg),
        klDiv (latent2nKernel 10 enc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
          (Q (p.1, p.2.1, p.2.2.1)) ≠ ⊤) ∧
      ¬ (1 - (1 / 2 : ℝ) ≤ (baseSS'WLaw μ 10 alg).real
        {p | hD (empRisk enc dec p.2.1 p.2.2) (empRisk enc dec p.1 p.2.2) ≤
          (((klDiv (latent2nKernel 10 enc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
              (Q (p.1, p.2.1, p.2.2.1))).toReal + Real.log ((10 : ℝ) / (1 / 2))) / 10) +
          condLabelShift 10 enc dec p.1 p.2.1 p.2.2}) := by
  have hkl_fin : ∀ᵐ p ∂(baseSS'WLaw ceDataLaw 10 ceAlg),
      klDiv (latent2nKernel 10 ceEnc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
        (cePrior (p.1, p.2.1, p.2.2.1)) ≠ ⊤ :=
    Filter.Eventually.of_forall fun p ↦
      ((klDiv_cePrior_le p.1 p.2.1 p.2.2.1).trans_lt ENNReal.ofReal_lt_top).ne
  have hlog20 : Real.log ((10 : ℝ) / (1 / 2)) < 5 * Real.log 2 :=
    (Real.log_lt_log (by norm_num) (by norm_num : (10 : ℝ) / (1 / 2) < (2 : ℝ) ^ 5)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  let ev := {p : (Fin 10 → ℝ × Fin 2) × (Fin 10 → ℝ × Fin 2) × ((Fin 10 → ℝ) × Unit) |
      hD (empRisk ceEnc ceDec p.2.1 p.2.2) (empRisk ceEnc ceDec p.1 p.2.2) ≤
        (((klDiv (latent2nKernel 10 ceEnc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
            (cePrior (p.1, p.2.1, p.2.2.1))).toReal + Real.log ((10 : ℝ) / (1 / 2))) / 10) +
        condLabelShift 10 ceEnc ceDec p.1 p.2.1 p.2.2}
  have hev_false : ∀ᵐ p ∂(baseSS'WLaw ceDataLaw 10 ceAlg), p ∉ ev := by
    filter_upwards [ce_ae_risks_and_labels] with p hp hmem
    have hhD : hD (empRisk ceEnc ceDec p.2.1 p.2.2) (empRisk ceEnc ceDec p.1 p.2.2) = 2 := by
      rw [hp.2.1, hp.1, hD_def, binEntropy2_one, binEntropy2_zero, add_zero, binEntropy2_half]; ring
    have hcond0 : condLabelShift 10 ceEnc ceDec p.1 p.2.1 p.2.2 = 0 := by
      rw [condLabelShift_def, hp.2.2.1, hp.2.2.2]; simp [hLabelShift_def]
    have hkl_real : (klDiv (latent2nKernel 10 ceEnc
        (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
        (cePrior (p.1, p.2.1, p.2.2.1))).toReal ≤ 20 * Real.log 2 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (klDiv_cePrior_le p.1 p.2.1 p.2.2.1)).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg (by norm_num) log_two_pos.le))
    have hmem' : hD (empRisk ceEnc ceDec p.2.1 p.2.2) (empRisk ceEnc ceDec p.1 p.2.2) ≤
        (((klDiv (latent2nKernel 10 ceEnc (datasetFeatures p.1, datasetFeatures p.2.1, p.2.2.1))
            (cePrior (p.1, p.2.1, p.2.2.1))).toReal + Real.log ((10 : ℝ) / (1 / 2))) / 10) +
        condLabelShift 10 ceEnc ceDec p.1 p.2.1 p.2.2 := hmem
    have := log_two_lt_three_fourths; linarith
  have hnull : baseSS'WLaw ceDataLaw 10 ceAlg ev = 0 := by simpa [ae_iff] using hev_false
  have hmeas0 : (baseSS'WLaw ceDataLaw 10 ceAlg).real ev = 0 := by
    rw [Measure.real, hnull, ENNReal.toReal_zero]
  exact ⟨ceDataLaw, ceAlg, ceEnc, ceDec, cePrior, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, isSymmetricPrior_cePrior, hkl_fin, by rw [hmeas0]; norm_num⟩

end NonVacuityAndCounterexamples

end Papers.arxiv_2502_15540
