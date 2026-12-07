module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Su, Jianming Huang, Yang Yusen, Zhongxi
   Fang, Hiroyuki Kasai, "Navigating the Exploration-Exploitation Tradeoff in Inference-Time
   Scaling of Diffusion Models", arXiv:2508.12361 (v1), https://arxiv.org/abs/2508.12361v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.Basic
public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckSmoothing.Tweedie
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.IonescuTulcea.PartialTraj

import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Diffusion Models, SDE Samplers, and Tweedie Denoising Estimate

This module formalizes the discrete-time denoising diffusion probabilistic model (DDPM)
framework, score-based reverse Markov transitions, finite-horizon marginal likelihoods,
noise-sequence SDE generation strategies, and the Tweedie denoising estimate on a
finite-dimensional real inner product space `E`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_12361.alphaBar`: cumulative noise schedule
  $\bar{\alpha}(t) = \prod_{j=1}^t (1 - \beta_j)$.
- `Papers.arxiv_2508_12361.ddpmForwardKernel`: isotropic Gaussian forward kernel
  $x_{t-1} \mapsto \mathcal{N}(\sqrt{1 - \beta_t}\,x_{t-1}, \beta_t I)$.
- `Papers.arxiv_2508_12361.ddpmMarginal`,
  `Papers.arxiv_2508_12361.ddpmMarginal_eq_ouLaw`,
  `Papers.arxiv_2508_12361.ddpmMarginal_eq_withDensity`: forward marginal distribution after
  `t` steps and its identification with `ProbabilityTheory.ouLaw` and its Lebesgue density.
- `Papers.arxiv_2508_12361.ddpmReverseKernel`,
  `Papers.arxiv_2508_12361.ddpmReverseKernel_eq_withDensity`: score-based reverse Gaussian
  transition kernel $x_t \mapsto \mathcal{N}(x_t + \sigma_t s(x_t, t), \sigma_t^2 I)$.
- `Papers.arxiv_2508_12361.ddpmReverseStepKernel`,
  `Papers.arxiv_2508_12361.ddpmReverseTrajKernel`,
  `Papers.arxiv_2508_12361.ddpmReverseTrajLaw`,
  `Papers.arxiv_2508_12361.ddpmReverseTrajLaw_map_zero`,
  `Papers.arxiv_2508_12361.ddpmReverseTrajLaw_map_eval_succ`,
  `Papers.arxiv_2508_12361.ddpmMarginalLikelihood`,
  `Papers.arxiv_2508_12361.ddpmMarginalLikelihood_zero`,
  `Papers.arxiv_2508_12361.ddpmMarginalLikelihood_succ`,
  `Papers.arxiv_2508_12361.ddpmMarginalLikelihood_succ_last`: finite-horizon reverse
  trajectory law constructed via `ProbabilityTheory.Kernel.partialTraj` and Chapman--Kolmogorov
  factorization of the marginal likelihood.
- `Papers.arxiv_2508_12361.ddpmSamplingStep`,
  `Papers.arxiv_2508_12361.ddpmSamplingMap`,
  `Papers.arxiv_2508_12361.map_ddpmSamplingMap`: deterministic SDE sampling trajectory map
  from initial noise and Gaussian increments $(x_T, \epsilon_T, \ldots, \epsilon_1)$ whose
  pushforward reproduces `ddpmMarginalLikelihood`.
- `Papers.arxiv_2508_12361.tweedieEstimate`,
  `Papers.arxiv_2508_12361.tweedieEstimate_eq_integral_ouReverseKernel`,
  `Papers.arxiv_2508_12361.tweedieEstimate_ae_eq_condDistrib`,
  `Papers.arxiv_2508_12361.tweedieEstimate_ae_eq_condDistrib_of_eq`,
  `Papers.arxiv_2508_12361.tweedieEstimate_stdGaussian`: Tweedie posterior-mean estimator
  and its identification with the reverse conditional expectation.

## Source correspondence

- `arxiv1.0.tex` (`arXiv:2508.12361v1`):
  - Section 3.1, Eq. (1): `alphaBar`, `ddpmForwardKernel`, `ddpmForwardKernel_eq_withDensity`,
    `ddpmMarginal`, `ddpmMarginal_eq_ouLaw`, `ddpmMarginal_eq_withDensity`.
  - Section 3.1, Eq. (3): `ddpmReverseKernel`, `ddpmReverseKernel_eq_withDensity`.
  - Section 3.1, Eq. (2) and SDE generation strategy: `ddpmReverseStepKernel`,
    `ddpmReverseTrajKernel`, `ddpmReverseTrajLaw`, `ddpmMarginalLikelihood`,
    `ddpmMarginalLikelihood_zero`, `ddpmMarginalLikelihood_succ`,
    `ddpmMarginalLikelihood_succ_last`, `ddpmSamplingStep`, `ddpmSamplingMap`,
    `map_ddpmSamplingMap`.
  - Section 4.2, Definition 1: `tweedieEstimate`,
    `tweedieEstimate_eq_integral_ouReverseKernel`, `tweedieEstimate_ae_eq_condDistrib`,
    `tweedieEstimate_stdGaussian`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_12361

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory Real
open scoped ENNReal Gradient RealInnerProductSpace

section CumulativeSchedule

/-- Cumulative noise schedule $\bar{\alpha}(t) = \prod_{j=1}^t (1 - \beta_j)$. -/
@[expose] def alphaBar (β : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 t, (1 - β j)

/-- Defining product formula for `alphaBar`. -/
theorem alphaBar_def (β : ℕ → ℝ) (t : ℕ) :
    alphaBar β t = ∏ j ∈ Finset.Icc 1 t, (1 - β j) := rfl

/-- At `t = 0`, the cumulative noise schedule `alphaBar β 0` equals `1`. -/
@[simp]
theorem alphaBar_zero (β : ℕ → ℝ) : alphaBar β 0 = 1 := by
  simp [alphaBar]

/-- Step recurrence for the cumulative noise schedule `alphaBar`. -/
theorem alphaBar_succ (β : ℕ → ℝ) (t : ℕ) :
    alphaBar β (t + 1) = alphaBar β t * (1 - β (t + 1)) := by
  rw [alphaBar_def, alphaBar_def, Finset.prod_Icc_succ_top (Nat.succ_pos t)]

/-- At `t = 1`, `alphaBar β 1 = 1 - β 1`. -/
@[simp]
theorem alphaBar_one (β : ℕ → ℝ) : alphaBar β 1 = 1 - β 1 := by
  rw [alphaBar_succ, alphaBar_zero, one_mul]

/-- Nonnegativity of `alphaBar β t` when every step variance `β j` lies in `[0, 1]`. -/
theorem alphaBar_nonneg {β : ℕ → ℝ} {t : ℕ} (hβ : ∀ j ∈ Finset.Icc 1 t, β j ∈ Set.Icc 0 1) :
    0 ≤ alphaBar β t := by
  rw [alphaBar_def]
  exact Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hβ j hj).2

/-- Upper bound `alphaBar β t ≤ 1` when every step variance `β j` lies in `[0, 1]`. -/
theorem alphaBar_le_one {β : ℕ → ℝ} {t : ℕ} (hβ : ∀ j ∈ Finset.Icc 1 t, β j ∈ Set.Icc 0 1) :
    alphaBar β t ≤ 1 := by
  rw [alphaBar_def]
  exact Finset.prod_le_one₀ (fun j hj ↦ sub_nonneg.mpr (hβ j hj).2)
    fun j hj ↦ sub_le_self 1 (hβ j hj).1

/-- Strict positivity of `alphaBar β t` whenever `β j < 1` for all `1 ≤ j ≤ t`. -/
theorem alphaBar_pos {β : ℕ → ℝ} {t : ℕ} (hβ : ∀ j ∈ Finset.Icc 1 t, β j < 1) :
    0 < alphaBar β t := by
  rw [alphaBar_def]
  exact Finset.prod_pos fun j hj ↦ sub_pos.mpr (hβ j hj)

/-- Strict inequality `alphaBar β t < 1` when all step variances lie in `[0, 1]` and at least one
step `j ∈ [1, t]` has `0 < β j`. -/
theorem alphaBar_lt_one {β : ℕ → ℝ} {t : ℕ} (hβ : ∀ j ∈ Finset.Icc 1 t, β j ∈ Set.Icc 0 1)
    (hpos : ∃ j ∈ Finset.Icc 1 t, 0 < β j) : alphaBar β t < 1 := by
  obtain ⟨j₀, hj₀, hβj₀⟩ := hpos
  have hle : ∀ j ∈ Finset.Icc 1 t, 1 - β j ≤ 1 := fun j hj ↦ sub_le_self 1 (hβ j hj).1
  have hnn : ∀ j ∈ Finset.Icc 1 t, 0 ≤ 1 - β j := fun j hj ↦ sub_nonneg.mpr (hβ j hj).2
  have herase : ∏ j ∈ (Finset.Icc 1 t).erase j₀, (1 - β j) ≤ 1 :=
    Finset.prod_le_one₀ (fun j hj ↦ hnn j (Finset.mem_of_mem_erase hj))
      fun j hj ↦ hle j (Finset.mem_of_mem_erase hj)
  have hsplit : alphaBar β t = (1 - β j₀) * ∏ j ∈ (Finset.Icc 1 t).erase j₀, (1 - β j) := by
    rw [alphaBar_def, ← Finset.mul_prod_erase _ _ hj₀]
  have hj₀_lt : 1 - β j₀ < 1 := sub_lt_self 1 hβj₀
  have hj₀_nn : 0 ≤ 1 - β j₀ := hnn j₀ hj₀
  have herase_nn : 0 ≤ ∏ j ∈ (Finset.Icc 1 t).erase j₀, (1 - β j) :=
    Finset.prod_nonneg fun j hj ↦ hnn j (Finset.mem_of_mem_erase hj)
  nlinarith

end CumulativeSchedule

section ForwardChain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Single-step DDPM forward Gaussian Markov kernel sending `x` to the pushforward of
`stdGaussian E` along `z ↦ √(1 - β) • x + √β • z`. -/
@[expose] def ddpmForwardKernel (β : ℝ) : Kernel E E :=
  (Kernel.id ×ₖ Kernel.const E (stdGaussian E)).map
    (fun p : E × E ↦ √(1 - β) • p.1 + √β • p.2)

omit [BorelSpace E] in
/-- Defining formula for `ddpmForwardKernel`. -/
theorem ddpmForwardKernel_def (β : ℝ) :
    ddpmForwardKernel (E := E) β =
      (Kernel.id ×ₖ Kernel.const E (stdGaussian E)).map
        (fun p : E × E ↦ √(1 - β) • p.1 + √β • p.2) := rfl

/-- Every `ddpmForwardKernel β` is a Markov kernel. -/
instance isMarkovKernel_ddpmForwardKernel (β : ℝ) :
    IsMarkovKernel (ddpmForwardKernel (E := E) β) := by
  rw [ddpmForwardKernel_def]
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Explicit evaluation of `ddpmForwardKernel β x` as an affine pushforward of `stdGaussian E`. -/
theorem ddpmForwardKernel_apply (β : ℝ) (x : E) :
    ddpmForwardKernel β x = (stdGaussian E).map (fun z ↦ √(1 - β) • x + √β • z) := by
  rw [ddpmForwardKernel_def, Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- At `β = 0`, `ddpmForwardKernel 0` reduces to the deterministic identity kernel. -/
@[simp]
theorem ddpmForwardKernel_zero : ddpmForwardKernel (E := E) 0 = Kernel.id := by
  ext1 x
  rw [ddpmForwardKernel_apply]
  simp [Kernel.id_apply]

/-- At `β = 1`, `ddpmForwardKernel 1` outputs `stdGaussian E` independently of the input. -/
@[simp]
theorem ddpmForwardKernel_one : ddpmForwardKernel (E := E) 1 = Kernel.const E (stdGaussian E) := by
  ext1 x
  rw [ddpmForwardKernel_apply]
  simp

/-- Isotropic Gaussian Lebesgue density representation of `ddpmForwardKernel β x` for `0 < β`. -/
theorem ddpmForwardKernel_eq_withDensity {β : ℝ} (hβ : 0 < β) (x : E) :
    ddpmForwardKernel β x =
      volume.withDensity fun y ↦
        ENNReal.ofReal ((2 * π * β) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖y - √(1 - β) • x‖ ^ 2 / (2 * β))) := by
  rw [ddpmForwardKernel_apply,
    ProbabilityTheory.map_add_smul_stdGaussian (Real.sqrt_pos.mpr hβ) (√(1 - β) • x),
    Real.sq_sqrt hβ.le]

/-- Composing a measure `Q` with `ddpmForwardKernel β` equals pushing `Q.prod (stdGaussian E)`
forward along `(x, z) ↦ √(1 - β) • x + √β • z`. -/
theorem ddpmForwardKernel_comp (Q : Measure E) (β : ℝ) :
    ddpmForwardKernel β ∘ₘ Q =
      (Q.prod (stdGaussian E)).map (fun p : E × E ↦ √(1 - β) • p.1 + √β • p.2) := by
  let f : E × E → E := fun p ↦ √(1 - β) • p.1 + √β • p.2
  have hf : Measurable f := by fun_prop
  rw [Measure.prod_eq_of_sfinite,
    Measure.map_bind (Measurable.map_prodMk_left (ν := stdGaussian E)).aemeasurable
      hf.aemeasurable]
  refine Measure.bind_congr_right (ae_of_all Q fun x ↦ ?_)
  dsimp only
  rw [ddpmForwardKernel_apply, Measure.map_map hf (by fun_prop)]
  rfl

/-- Marginal distribution of the `t`-step DDPM forward chain starting from `P`. -/
@[expose] def ddpmMarginal (P : Measure E) (β : ℕ → ℝ) : ℕ → Measure E
  | 0 => P
  | t + 1 => ddpmForwardKernel (β (t + 1)) ∘ₘ ddpmMarginal P β t

omit [BorelSpace E] in
/-- Base case `t = 0` of `ddpmMarginal`. -/
@[simp]
theorem ddpmMarginal_zero (P : Measure E) (β : ℕ → ℝ) :
    ddpmMarginal P β 0 = P := rfl

omit [BorelSpace E] in
/-- Recursive transition equation for `ddpmMarginal`. -/
theorem ddpmMarginal_succ (P : Measure E) (β : ℕ → ℝ) (t : ℕ) :
    ddpmMarginal P β (t + 1) = ddpmForwardKernel (β (t + 1)) ∘ₘ ddpmMarginal P β t := rfl

/-- `ddpmMarginal P β t` is finite whenever `P` is finite. -/
instance isFiniteMeasure_ddpmMarginal (P : Measure E) [IsFiniteMeasure P] (β : ℕ → ℝ) (t : ℕ) :
    IsFiniteMeasure (ddpmMarginal P β t) := by
  induction t with
  | zero => simpa using inferInstanceAs (IsFiniteMeasure P)
  | succ t ih =>
    rw [ddpmMarginal_succ]
    infer_instance

/-- `ddpmMarginal P β t` is a probability measure whenever `P` is a probability measure. -/
instance isProbabilityMeasure_ddpmMarginal (P : Measure E) [IsProbabilityMeasure P]
    (β : ℕ → ℝ) (t : ℕ) : IsProbabilityMeasure (ddpmMarginal P β t) := by
  induction t with
  | zero => simpa using inferInstanceAs (IsProbabilityMeasure P)
  | succ t ih =>
    rw [ddpmMarginal_succ]
    infer_instance

/-- Exact identification of the `t`-step DDPM marginal with the Ornstein--Uhlenbeck smoothing
channel `ProbabilityTheory.ouLaw P √(1 - alphaBar β t)` whenever `β j ∈ [0, 1]` for
`1 ≤ j ≤ t`. -/
theorem ddpmMarginal_eq_ouLaw (P : Measure E) [IsFiniteMeasure P] {β : ℕ → ℝ} {t : ℕ}
    (hβ : ∀ j ∈ Finset.Icc 1 t, β j ∈ Set.Icc 0 1) :
    ddpmMarginal P β t = ProbabilityTheory.ouLaw P √(1 - alphaBar β t) := by
  induction t with
  | zero =>
    simp [ddpmMarginal_zero, alphaBar_zero, ProbabilityTheory.ouLaw_zero]
  | succ t ih =>
    have hβt : ∀ j ∈ Finset.Icc 1 t, β j ∈ Set.Icc 0 1 := fun j hj ↦
      hβ j (Finset.Icc_subset_Icc_right (Nat.le_succ t) hj)
    have hβ_next : β (t + 1) ∈ Set.Icc 0 1 :=
      hβ (t + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos t, le_rfl⟩)
    have ha_nn : 0 ≤ alphaBar β t := alphaBar_nonneg hβt
    have ha_le : alphaBar β t ≤ 1 := alphaBar_le_one hβt
    have h1b_nn : 0 ≤ 1 - β (t + 1) := sub_nonneg.mpr hβ_next.2
    have h1a_nn : 0 ≤ 1 - alphaBar β t := sub_nonneg.mpr ha_le
    have ha1_le : alphaBar β (t + 1) ≤ 1 := alphaBar_le_one hβ
    have h1a1_nn : 0 ≤ 1 - alphaBar β (t + 1) := sub_nonneg.mpr ha1_le
    let σ := √(1 - alphaBar β t)
    let τ := √(1 - alphaBar β (t + 1))
    let T1 : E × E →L[ℝ] E :=
      √(1 - β (t + 1)) • ContinuousLinearMap.fst ℝ E E +
        √(β (t + 1)) • ContinuousLinearMap.snd ℝ E E
    let Tσ : E × E →L[ℝ] E :=
      √(1 - σ ^ 2) • ContinuousLinearMap.fst ℝ E E + σ • ContinuousLinearMap.snd ℝ E E
    let Tτ : E × E →L[ℝ] E :=
      √(1 - τ ^ 2) • ContinuousLinearMap.fst ℝ E E + τ • ContinuousLinearMap.snd ℝ E E
    have hT1_fun : (T1 : E × E → E) = fun p : E × E ↦ √(1 - β (t + 1)) • p.1 + √(β (t + 1)) • p.2 :=
      by ext ⟨x, z⟩; simp [T1]
    have hTσ_fun : (Tσ : E × E → E) = ProbabilityTheory.ouPerturb σ := by
      ext ⟨x, z⟩; simp [Tσ, ProbabilityTheory.ouPerturb_def]
    have hTτ_fun : (Tτ : E × E → E) = ProbabilityTheory.ouPerturb τ := by
      ext ⟨x, z⟩; simp [Tτ, ProbabilityTheory.ouPerturb_def]
    have hσ_sq : σ ^ 2 = 1 - alphaBar β t := Real.sq_sqrt h1a_nn
    have hτ_sq : τ ^ 2 = 1 - alphaBar β (t + 1) := Real.sq_sqrt h1a1_nn
    have h1_σ : √(1 - σ ^ 2) = √(alphaBar β t) := by rw [hσ_sq, sub_sub_cancel]
    have h1_τ : √(1 - τ ^ 2) = √(alphaBar β (t + 1)) := by rw [hτ_sq, sub_sub_cancel]
    have hmul_sqrt : √(alphaBar β t) * √(1 - β (t + 1)) = √(alphaBar β (t + 1)) := by
      rw [← Real.sqrt_mul ha_nn, alphaBar_succ]
    have hvar : (σ * √(1 - β (t + 1))) ^ 2 + (√(β (t + 1))) ^ 2 = τ ^ 2 := by
      rw [mul_pow, hσ_sq, Real.sq_sqrt h1b_nn, Real.sq_sqrt hβ_next.1, hτ_sq, alphaBar_succ]
      ring
    change ddpmMarginal P β (t + 1) = ProbabilityTheory.ouLaw P τ
    rw [ProbabilityTheory.ouLaw_def]
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    have hL1 : (L.comp T1).comp (.inl ℝ E E) = √(1 - β (t + 1)) • L := by ext x; simp [T1]
    have hL2 : (L.comp T1).comp (.inr ℝ E E) = √(β (t + 1)) • L := by ext z; simp [T1]
    have hLσ1 : ((√(1 - β (t + 1)) • L).comp Tσ).comp (.inl ℝ E E) =
        √(alphaBar β (t + 1)) • L := by
      ext x
      simp [Tσ, h1_σ]
      linear_combination L x * hmul_sqrt
    have hLσ2 : ((√(1 - β (t + 1)) • L).comp Tσ).comp (.inr ℝ E E) =
        (σ * √(1 - β (t + 1))) • L := by
      ext z
      simp [Tσ]
      ring
    have hLτ1 : (L.comp Tτ).comp (.inl ℝ E E) = √(alphaBar β (t + 1)) • L := by
      ext x; simp [Tτ, h1_τ]
    have hLτ2 : (L.comp Tτ).comp (.inr ℝ E E) = τ • L := by
      ext z; simp [Tτ]
    have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
    have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
    rw [ddpmMarginal_succ, ddpmForwardKernel_comp, ← hT1_fun,
      charFunDual_map, charFunDual_prod, hL1, hL2, ih hβt,
      ProbabilityTheory.ouLaw_def, ← hTσ_fun, charFunDual_map, charFunDual_prod, hLσ1, hLσ2,
      ← hTτ_fun, charFunDual_map, charFunDual_prod, hLτ1, hLτ2,
      charFunDual_stdGaussian, charFunDual_stdGaussian, charFunDual_stdGaussian, mul_assoc,
      ← Complex.exp_add]
    congr 1
    congr 1
    simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hτ0,
      Real.norm_of_nonneg (mul_nonneg hσ0 (Real.sqrt_nonneg _))]
    norm_cast
    linear_combination -(‖L‖ ^ 2 / 2) * hvar

/-- Lebesgue density representation of the `t`-step DDPM marginal when `alphaBar β t < 1`. -/
theorem ddpmMarginal_eq_withDensity (P : Measure E) [IsProbabilityMeasure P] {β : ℕ → ℝ} {t : ℕ}
    (hβ : ∀ j ∈ Finset.Icc 1 t, β j ∈ Set.Icc 0 1) (ht : alphaBar β t < 1) :
    ddpmMarginal P β t =
      volume.withDensity fun u ↦
        ENNReal.ofReal (ProbabilityTheory.ouSmoothedPDF P √(1 - alphaBar β t) u) := by
  rw [ddpmMarginal_eq_ouLaw P hβ]
  exact ProbabilityTheory.ouLaw_eq_withDensity P (Real.sqrt_pos.mpr (sub_pos.mpr ht))

/-- The standard Gaussian is invariant under every `ddpmMarginal` with schedule in `[0, 1]`,
yielding the isotropic Gaussian Lebesgue density. -/
theorem ddpmMarginal_stdGaussian_eq_withDensity {β : ℕ → ℝ} {t : ℕ}
    (hβ : ∀ j ∈ Finset.Icc 1 t, β j ∈ Set.Icc 0 1) :
    ddpmMarginal (stdGaussian E) β t =
      volume.withDensity fun x ↦
        ENNReal.ofReal ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)) := by
  have ha_le : alphaBar β t ≤ 1 := alphaBar_le_one hβ
  have ha_nn : 0 ≤ alphaBar β t := alphaBar_nonneg hβ
  have hσ0 : 0 ≤ √(1 - alphaBar β t) := Real.sqrt_nonneg _
  have hσ1 : √(1 - alphaBar β t) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
  rw [ddpmMarginal_eq_ouLaw (stdGaussian E) hβ,
    ProbabilityTheory.ouLaw_stdGaussian hσ0 hσ1,
    TauCeti.Probability.stdGaussian_eq_withDensity_norm E]

end ForwardChain

private lemma map_prodAssoc_symm {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (τ : Measure γ)
    [SFinite ν] [SFinite τ] :
    (μ.prod (ν.prod τ)).map MeasurableEquiv.prodAssoc.symm = (μ.prod ν).prod τ := by
  rw [Measure.prod_eq_of_sfinite μ (ν.prod τ),
    Measure.map_bind (Measurable.map_prodMk_left (ν := ν.prod τ)).aemeasurable
      MeasurableEquiv.prodAssoc.symm.measurable.aemeasurable,
    Measure.prod_eq_of_sfinite (μ.prod ν) τ,
    Measure.prod_eq_of_sfinite μ ν,
    Measure.bind_bind (Measurable.map_prodMk_left (ν := ν)).aemeasurable
      (Measurable.map_prodMk_left (ν := τ)).aemeasurable]
  refine Measure.bind_congr_right (ae_of_all μ fun x ↦ ?_)
  dsimp only
  rw [Measure.bind_map measurable_prodMk_left.aemeasurable
      (Measurable.map_prodMk_left (ν := τ)).aemeasurable,
    Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable measurable_prodMk_left,
    Measure.prod_eq_of_sfinite ν τ,
    Measure.map_bind (Measurable.map_prodMk_left (ν := τ)).aemeasurable
      (MeasurableEquiv.prodAssoc.symm.measurable.comp measurable_prodMk_left).aemeasurable]
  refine Measure.bind_congr_right (ae_of_all ν fun y ↦ ?_)
  dsimp only
  rw [Measure.map_map (MeasurableEquiv.prodAssoc.symm.measurable.comp measurable_prodMk_left)
    measurable_prodMk_left]
  rfl

private def chainFold {E : Type*} [MeasurableSpace E] (μ : Measure E) (η : ℕ → Kernel E E) :
    ℕ → Measure E
  | 0 => μ
  | k + 1 => η k ∘ₘ chainFold μ η k

private lemma chainFold_congr {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {η₁ η₂ : ℕ → Kernel E E} {n : ℕ} (h : ∀ k < n, η₁ k = η₂ k) :
    chainFold μ η₁ n = chainFold μ η₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chainFold, chainFold, h n (Nat.lt_succ_self n),
      ih (fun k hk ↦ h k (Nat.lt_trans hk (Nat.lt_succ_self n)))]

section ReverseChain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Score-based reverse DDPM transition kernel at timestep `t`. When `x ↦ s x t` is measurable,
it maps `x` to the Gaussian law `(stdGaussian E).map (fun z ↦ x + σ t • s x t + σ t • z)`;
otherwise it defaults to `Kernel.id`. -/
@[expose] def ddpmReverseKernel (s : E → ℕ → E) (σ : ℕ → ℝ) (t : ℕ) : Kernel E E :=
  @ite (Kernel E E) (Measurable (fun x ↦ s x t)) (Classical.propDecidable _)
    ((Kernel.id ×ₖ Kernel.const E (stdGaussian E)).map
      (fun p : E × E ↦ p.1 + σ t • s p.1 t + σ t • p.2))
    Kernel.id

omit [BorelSpace E] in
/-- Defining formula for `ddpmReverseKernel`. -/
theorem ddpmReverseKernel_def (s : E → ℕ → E) (σ : ℕ → ℝ) (t : ℕ) :
    ddpmReverseKernel (E := E) s σ t =
      @ite (Kernel E E) (Measurable (fun x ↦ s x t)) (Classical.propDecidable _)
        ((Kernel.id ×ₖ Kernel.const E (stdGaussian E)).map
          (fun p : E × E ↦ p.1 + σ t • s p.1 t + σ t • p.2))
        Kernel.id := rfl

omit [BorelSpace E] in
/-- Reduction of `ddpmReverseKernel` when `x ↦ s x t` is measurable. -/
theorem ddpmReverseKernel_of_measurable (s : E → ℕ → E) (σ : ℕ → ℝ) {t : ℕ}
    (hs : Measurable (fun x ↦ s x t)) :
    ddpmReverseKernel s σ t =
      (Kernel.id ×ₖ Kernel.const E (stdGaussian E)).map
        (fun p : E × E ↦ p.1 + σ t • s p.1 t + σ t • p.2) := by
  classical
  rw [ddpmReverseKernel_def]
  simp [hs]

/-- Every `ddpmReverseKernel s σ t` is a Markov kernel. -/
instance isMarkovKernel_ddpmReverseKernel (s : E → ℕ → E) (σ : ℕ → ℝ) (t : ℕ) :
    IsMarkovKernel (ddpmReverseKernel (E := E) s σ t) := by
  classical
  by_cases hs : Measurable (fun x ↦ s x t)
  · rw [ddpmReverseKernel_of_measurable s σ hs]
    have hm : Measurable (fun p : E × E ↦ p.1 + σ t • s p.1 t + σ t • p.2) :=
      (measurable_fst.add ((hs.comp measurable_fst).const_smul (σ t))).add
        (measurable_snd.const_smul (σ t))
    exact Kernel.IsMarkovKernel.map _ hm
  · have hid : ddpmReverseKernel (E := E) s σ t = Kernel.id := by
      rw [ddpmReverseKernel_def]
      simp [hs]
    rw [hid]
    infer_instance

/-- Evaluation of `ddpmReverseKernel s σ t x` as an affine pushforward of `stdGaussian E` when
`x ↦ s x t` is measurable. -/
theorem ddpmReverseKernel_apply_of_measurable (s : E → ℕ → E) (σ : ℕ → ℝ) {t : ℕ}
    (hs : Measurable (fun x ↦ s x t)) (x : E) :
    ddpmReverseKernel s σ t x =
      (stdGaussian E).map (fun z ↦ x + σ t • s x t + σ t • z) := by
  have hm : Measurable (fun p : E × E ↦ p.1 + σ t • s p.1 t + σ t • p.2) :=
    (measurable_fst.add ((hs.comp measurable_fst).const_smul (σ t))).add
      (measurable_snd.const_smul (σ t))
  rw [ddpmReverseKernel_of_measurable s σ hs, Kernel.map_apply _ hm, Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hm (by fun_prop)]
  rfl

/-- Isotropic Gaussian Lebesgue density representation of `ddpmReverseKernel s σ t x` for
`0 < σ t` when `x ↦ s x t` is measurable. -/
theorem ddpmReverseKernel_eq_withDensity (s : E → ℕ → E) (σ : ℕ → ℝ) {t : ℕ}
    (hs : Measurable (fun x ↦ s x t)) (hσ : 0 < σ t) (x : E) :
    ddpmReverseKernel s σ t x =
      volume.withDensity fun y ↦
        ENNReal.ofReal ((2 * π * (σ t) ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖y - (x + σ t • s x t)‖ ^ 2 / (2 * (σ t) ^ 2))) := by
  rw [ddpmReverseKernel_apply_of_measurable s σ hs x]
  exact ProbabilityTheory.map_add_smul_stdGaussian hσ (x + σ t • s x t)

/-- Composing a measure `Q` with `ddpmReverseKernel s σ t` when `x ↦ s x t` is measurable equals
pushing `Q.prod (stdGaussian E)` forward along `(x, z) ↦ x + σ t • s x t + σ t • z`. -/
theorem ddpmReverseKernel_comp_of_measurable (Q : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ)
    {t : ℕ} (hs : Measurable (fun x ↦ s x t)) :
    ddpmReverseKernel s σ t ∘ₘ Q =
      (Q.prod (stdGaussian E)).map (fun p : E × E ↦ p.1 + σ t • s p.1 t + σ t • p.2) := by
  let f : E × E → E := fun p ↦ p.1 + σ t • s p.1 t + σ t • p.2
  have hf : Measurable f :=
    (measurable_fst.add ((hs.comp measurable_fst).const_smul (σ t))).add
      (measurable_snd.const_smul (σ t))
  rw [Measure.prod_eq_of_sfinite,
    Measure.map_bind (Measurable.map_prodMk_left (ν := stdGaussian E)).aemeasurable
      hf.aemeasurable]
  refine Measure.bind_congr_right (ae_of_all Q fun x ↦ ?_)
  dsimp only
  rw [ddpmReverseKernel_apply_of_measurable s σ hs x, Measure.map_map hf (by fun_prop)]
  rfl

/-- Whenever `σ t = 0`, `ddpmReverseKernel s σ t` reduces to the deterministic identity
kernel. -/
theorem ddpmReverseKernel_eq_id_of_sigma_eq_zero (s : E → ℕ → E) {σ : ℕ → ℝ} {t : ℕ}
    (hσ : σ t = 0) : ddpmReverseKernel (E := E) s σ t = Kernel.id := by
  classical
  by_cases hs : Measurable (fun x ↦ s x t)
  · ext1 x
    rw [ddpmReverseKernel_apply_of_measurable s σ hs x, hσ]
    simp [Kernel.id_apply]
  · rw [ddpmReverseKernel_def]
    simp [hs]

/-- Single-step Markov kernel family indexed by forward simulation time `k ↦ T - k` for
constructing the finite-horizon reverse diffusion trajectory via `partialTraj`. -/
@[expose] def ddpmReverseStepKernel (s : E → ℕ → E) (σ : ℕ → ℝ) (T k : ℕ) :
    Kernel (Π _ : Finset.Iic k, E) E :=
  (ddpmReverseKernel s σ (T - k)).comap
    (fun x ↦ x ⟨k, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

omit [BorelSpace E] in
/-- Defining formula for `ddpmReverseStepKernel`. -/
theorem ddpmReverseStepKernel_def (s : E → ℕ → E) (σ : ℕ → ℝ) (T k : ℕ) :
    ddpmReverseStepKernel (E := E) s σ T k =
      (ddpmReverseKernel s σ (T - k)).comap
        (fun x ↦ x ⟨k, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _) := rfl

omit [BorelSpace E] in
/-- Evaluating `ddpmReverseStepKernel s σ T k` on a partial trajectory `x` depends only on the
terminal coordinate `x ⟨k, _⟩`. -/
@[simp]
theorem ddpmReverseStepKernel_apply (s : E → ℕ → E) (σ : ℕ → ℝ) (T k : ℕ)
    (x : Π _ : Finset.Iic k, E) :
    ddpmReverseStepKernel s σ T k x =
      ddpmReverseKernel s σ (T - k) (x ⟨k, Finset.mem_Iic.2 le_rfl⟩) := rfl

/-- Every step kernel `ddpmReverseStepKernel s σ T k` is a Markov kernel. -/
instance isMarkovKernel_ddpmReverseStepKernel (s : E → ℕ → E) (σ : ℕ → ℝ) (T k : ℕ) :
    IsMarkovKernel (ddpmReverseStepKernel (E := E) s σ T k) := by
  rw [ddpmReverseStepKernel]
  exact Kernel.IsMarkovKernel.comap _ _

/-- Reverse trajectory Markov kernel mapping initial sample `x_T` to the full reverse-time
trajectory on `Π i : Set.Iic T, E` (with coordinate `0` representing `x_T` and coordinate `T`
representing `x_0`). -/
@[expose] def ddpmReverseTrajKernel (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ) :
    Kernel E (Π _ : Set.Iic T, E) :=
  ((Kernel.partialTraj (X := fun _ : ℕ ↦ E) (ddpmReverseStepKernel s σ T) 0 T).comap
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ E)).symm
      (MeasurableEquiv.piUnique _).symm.measurable).map
    (MeasurableEquiv.piCongrLeft (fun _ : Set.Iic T ↦ E) (Equiv.IicFinsetSet T))

omit [BorelSpace E] in
/-- Defining formula for `ddpmReverseTrajKernel`. -/
theorem ddpmReverseTrajKernel_def (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ) :
    ddpmReverseTrajKernel (E := E) s σ T =
      ((Kernel.partialTraj (X := fun _ : ℕ ↦ E) (ddpmReverseStepKernel s σ T) 0 T).comap
          (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ E)).symm
          (MeasurableEquiv.piUnique _).symm.measurable).map
        (MeasurableEquiv.piCongrLeft (fun _ : Set.Iic T ↦ E) (Equiv.IicFinsetSet T)) := rfl

/-- Every `ddpmReverseTrajKernel s σ T` is a Markov kernel. -/
instance isMarkovKernel_ddpmReverseTrajKernel (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ) :
    IsMarkovKernel (ddpmReverseTrajKernel (E := E) s σ T) := by
  rw [ddpmReverseTrajKernel]
  exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.measurable _)

/-- Joint trajectory law of the `T`-step reverse DDPM chain starting from `pT` on
`Π i : Set.Iic T, E`. -/
@[expose] def ddpmReverseTrajLaw (pT : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ) :
    Measure (Π _ : Set.Iic T, E) :=
  ddpmReverseTrajKernel s σ T ∘ₘ pT

omit [BorelSpace E] in
/-- Defining formula for `ddpmReverseTrajLaw`. -/
theorem ddpmReverseTrajLaw_def (pT : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ) :
    ddpmReverseTrajLaw pT s σ T = ddpmReverseTrajKernel s σ T ∘ₘ pT := rfl

/-- `ddpmReverseTrajLaw` is a probability measure whenever `pT` is a probability measure. -/
instance isProbabilityMeasure_ddpmReverseTrajLaw (pT : Measure E) [IsProbabilityMeasure pT]
    (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ) :
    IsProbabilityMeasure (ddpmReverseTrajLaw pT s σ T) := by
  rw [ddpmReverseTrajLaw]
  infer_instance

/-- Terminal marginal likelihood `p(x_0)` obtained by integrating out intermediate states along
the `T`-step reverse diffusion chain. -/
@[expose] def ddpmMarginalLikelihood (pT : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ) :
    Measure E :=
  (ddpmReverseTrajLaw pT s σ T).map (fun x ↦ x ⟨T, Set.mem_Iic.2 le_rfl⟩)

omit [BorelSpace E] in
/-- Defining formula for `ddpmMarginalLikelihood`. -/
theorem ddpmMarginalLikelihood_def (pT : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ) :
    ddpmMarginalLikelihood pT s σ T =
      (ddpmReverseTrajLaw pT s σ T).map (fun x ↦ x ⟨T, Set.mem_Iic.2 le_rfl⟩) := rfl

/-- `ddpmMarginalLikelihood` is a probability measure whenever `pT` is a probability measure. -/
instance isProbabilityMeasure_ddpmMarginalLikelihood (pT : Measure E) [IsProbabilityMeasure pT]
    (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ) :
    IsProbabilityMeasure (ddpmMarginalLikelihood pT s σ T) := by
  rw [ddpmMarginalLikelihood_def]
  infer_instance

private def stepMarginals (μ : Measure E) (η : ℕ → Kernel E E) (k : ℕ) : Measure E :=
  (Kernel.partialTraj (X := fun _ : ℕ ↦ E) (fun n ↦ (η n).comap
      (fun x : Π _ : Finset.Iic n, E ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩)
      (measurable_pi_apply _)) 0 k ∘ₘ
    μ.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ E)).symm).map
    (fun y ↦ y ⟨k, Finset.mem_Iic.2 le_rfl⟩)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma stepMarginals_zero (μ : Measure E) (η : ℕ → Kernel E E) :
    stepMarginals μ η 0 = μ := by
  rw [stepMarginals, Kernel.partialTraj_self, Measure.id_comp,
    Measure.map_map (measurable_pi_apply _) (MeasurableEquiv.piUnique _).symm.measurable]
  have hcomp : (fun y : Π _ : Finset.Iic 0, E ↦ y ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ E)).symm = id := by
    ext x
    simp [Unique.eq_default]
  rw [hcomp, Measure.map_id]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma stepMarginals_succ (μ : Measure E) (η : ℕ → Kernel E E)
    [∀ n, IsMarkovKernel (η n)] (k : ℕ) :
    stepMarginals μ η (k + 1) = η k ∘ₘ stepMarginals μ η k := by
  let κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, E) E := fun n ↦
    (η n).comap (fun x ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)
  have hmk : ∀ n, IsMarkovKernel (κ n) := fun n ↦ Kernel.IsMarkovKernel.comap _ _
  let μ₀ := μ.map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ E)).symm
  let evalk : (Π _ : Finset.Iic k, E) → E := fun x ↦ x ⟨k, Finset.mem_Iic.2 le_rfl⟩
  let evalk1 : (Π _ : Finset.Iic (k + 1), E) → E := fun x ↦ x ⟨k + 1, Finset.mem_Iic.2 le_rfl⟩
  change ((Kernel.partialTraj (X := fun _ : ℕ ↦ E) κ 0 (k + 1) ∘ₘ μ₀).map evalk1) =
    η k ∘ₘ ((Kernel.partialTraj (X := fun _ : ℕ ↦ E) κ 0 k ∘ₘ μ₀).map evalk)
  rw [Kernel.partialTraj_succ_eq_comp (Nat.zero_le k), Measure.map_comp _ _ (measurable_pi_apply _),
    Kernel.map_comp, Kernel.map_partialTraj_succ_self, ← Measure.comp_assoc]
  change κ k ∘ₘ (Kernel.partialTraj (X := fun _ : ℕ ↦ E) κ 0 k ∘ₘ μ₀) =
    η k ∘ₘ ((Kernel.partialTraj (X := fun _ : ℕ ↦ E) κ 0 k ∘ₘ μ₀).map evalk)
  dsimp only [κ]
  rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma stepMarginals_eq_chainFold (μ : Measure E) (η : ℕ → Kernel E E)
    [∀ n, IsMarkovKernel (η n)] (k : ℕ) :
    stepMarginals μ η k = chainFold μ η k := by
  induction k with
  | zero => exact stepMarginals_zero μ η
  | succ k ih => rw [stepMarginals_succ, chainFold, ih]

private lemma ddpmReverseTrajLaw_map_eval (pT : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ)
    {T k : ℕ} (hk : k ≤ T) :
    (ddpmReverseTrajLaw pT s σ T).map (fun x ↦ x ⟨k, Set.mem_Iic.2 hk⟩) =
      stepMarginals pT (fun j ↦ ddpmReverseKernel s σ (T - j)) k := by
  rw [ddpmReverseTrajLaw, ddpmReverseTrajKernel,
    Measure.map_comp _ _ (measurable_pi_apply _),
    ← Kernel.map_comp_right _ (MeasurableEquiv.measurable _) (measurable_pi_apply _)]
  let rest : (Π _ : Finset.Iic T, E) → (Π _ : Finset.Iic k, E) :=
    @Preorder.frestrictLe₂ ℕ _ (fun _ ↦ E) _ k T hk
  have hrest : Measurable rest := Preorder.measurable_frestrictLe₂ (X := fun _ ↦ E) hk
  have heval : (fun x : Π _ : Set.Iic T, E ↦ x ⟨k, Set.mem_Iic.2 hk⟩) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : Set.Iic T ↦ E) (Equiv.IicFinsetSet T)) =
      (fun y : Π _ : Finset.Iic k, E ↦ y ⟨k, Finset.mem_Iic.2 le_rfl⟩) ∘ rest := by
    ext y
    change (MeasurableEquiv.piCongrLeft (fun _ : Set.Iic T ↦ E) (Equiv.IicFinsetSet T) y)
      ((Equiv.IicFinsetSet T) ⟨k, Finset.mem_Iic.2 hk⟩) = _
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  rw [heval, ← Measure.map_comp _ _ ((measurable_pi_apply _).comp hrest),
    ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map,
    ← Measure.map_map (measurable_pi_apply _) hrest,
    Measure.map_comp _ _ hrest,
    Kernel.partialTraj_map_frestrictLe₂ 0 hk]
  rfl

/-- Pushing `ddpmReverseTrajLaw pT s σ T` forward to coordinate `0` recovers the initial
distribution `pT`. -/
@[simp]
theorem ddpmReverseTrajLaw_map_zero (pT : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ) :
    (ddpmReverseTrajLaw pT s σ T).map (fun x ↦ x ⟨0, Set.mem_Iic.2 (Nat.zero_le T)⟩) = pT := by
  rw [ddpmReverseTrajLaw_map_eval pT s σ (Nat.zero_le T), stepMarginals_zero]

/-- Step-by-step marginal Markov property of `ddpmReverseTrajLaw pT s σ T`: for every `k < T`,
the marginal at step `k + 1` is obtained by composing the step-`k` marginal with
`ddpmReverseKernel s σ (T - k)`. -/
theorem ddpmReverseTrajLaw_map_eval_succ (pT : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ)
    {T k : ℕ} (hk : k < T) :
    (ddpmReverseTrajLaw pT s σ T).map (fun x ↦ x ⟨k + 1, Set.mem_Iic.2 hk⟩) =
      ddpmReverseKernel s σ (T - k) ∘ₘ
        (ddpmReverseTrajLaw pT s σ T).map (fun x ↦ x ⟨k, Set.mem_Iic.2 hk.le⟩) := by
  rw [ddpmReverseTrajLaw_map_eval pT s σ hk, ddpmReverseTrajLaw_map_eval pT s σ hk.le]
  exact stepMarginals_succ pT (fun j ↦ ddpmReverseKernel s σ (T - j)) k

private lemma ddpmMarginalLikelihood_eq_chainFold (pT : Measure E) (s : E → ℕ → E)
    (σ : ℕ → ℝ) (T : ℕ) :
    ddpmMarginalLikelihood pT s σ T =
      chainFold pT (fun k ↦ ddpmReverseKernel s σ (T - k)) T := by
  rw [ddpmMarginalLikelihood_def, ddpmReverseTrajLaw_map_eval pT s σ le_rfl,
    stepMarginals_eq_chainFold]

omit [BorelSpace E] in
private lemma chainFold_shift (pT : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ) (T m : ℕ) :
    chainFold pT (fun k ↦ ddpmReverseKernel s σ (T + 1 - k)) (m + 1) =
      chainFold (ddpmReverseKernel s σ (T + 1) ∘ₘ pT)
        (fun k ↦ ddpmReverseKernel s σ (T - k)) m := by
  induction m with
  | zero => simp [chainFold]
  | succ m ih =>
    rw [chainFold, ih, chainFold, Nat.succ_sub_succ]

/-- At horizon `T = 0`, the marginal likelihood recovers `pT`. -/
@[simp]
theorem ddpmMarginalLikelihood_zero (pT : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ) :
    ddpmMarginalLikelihood pT s σ 0 = pT := by
  rw [ddpmMarginalLikelihood_eq_chainFold, chainFold]

/-- Chapman--Kolmogorov factorization peeling the initial transition `x_{T+1} → x_T` from the
`(T + 1)`-step reverse marginal likelihood. -/
theorem ddpmMarginalLikelihood_succ (pT : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ) :
    ddpmMarginalLikelihood pT s σ (T + 1) =
      ddpmMarginalLikelihood (ddpmReverseKernel s σ (T + 1) ∘ₘ pT) s σ T := by
  rw [ddpmMarginalLikelihood_eq_chainFold, ddpmMarginalLikelihood_eq_chainFold]
  exact chainFold_shift pT s σ T T

/-- Chapman--Kolmogorov factorization peeling the final denoising transition `x_1 → x_0` from
the `(T + 1)`-step reverse marginal likelihood. -/
theorem ddpmMarginalLikelihood_succ_last (pT : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ)
    (T : ℕ) :
    ddpmMarginalLikelihood pT s σ (T + 1) =
      ddpmReverseKernel s σ 1 ∘ₘ
        ddpmMarginalLikelihood pT (fun x t ↦ s x (t + 1)) (fun t ↦ σ (t + 1)) T := by
  rw [ddpmMarginalLikelihood_eq_chainFold, chainFold,
    show (T + 1) - T = 1 by omega, ddpmMarginalLikelihood_eq_chainFold]
  congr 1
  refine chainFold_congr fun k hk ↦ ?_
  rw [show T + 1 - k = T - k + 1 by omega]
  rfl

/-- Single deterministic SDE sampling step `x_{t-1} = x_t + σ_t s(x_t, t) + σ_t z`. -/
@[expose] def ddpmSamplingStep (s : E → ℕ → E) (σ : ℕ → ℝ) (t : ℕ) (x z : E) : E :=
  x + σ t • s x t + σ t • z

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Defining formula for `ddpmSamplingStep`. -/
theorem ddpmSamplingStep_def (s : E → ℕ → E) (σ : ℕ → ℝ) (t : ℕ) (x z : E) :
    ddpmSamplingStep s σ t x z = x + σ t • s x t + σ t • z := rfl

/-- Deterministic SDE generation map sending an initial sample and noise sequence
`(x_T, (ε_T, ..., ε_1))` to the generated sample `x_0`. -/
@[expose]
def ddpmSamplingMap (s : E → ℕ → E) (σ : ℕ → ℝ) : (T : ℕ) → E × (Fin T → E) → E
  | 0, p => p.1
  | T + 1, p =>
      ddpmSamplingMap s σ T
        (ddpmSamplingStep s σ (T + 1) p.1 (p.2 0), fun i : Fin T ↦ p.2 i.succ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- At horizon `T = 0`, `ddpmSamplingMap` returns the initial sample `x_0`. -/
@[simp]
theorem ddpmSamplingMap_zero (s : E → ℕ → E) (σ : ℕ → ℝ) (p : E × (Fin 0 → E)) :
    ddpmSamplingMap s σ 0 p = p.1 := rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Recursive step equation for `ddpmSamplingMap`. -/
theorem ddpmSamplingMap_succ (s : E → ℕ → E) (σ : ℕ → ℝ) (T : ℕ)
    (p : E × (Fin (T + 1) → E)) :
    ddpmSamplingMap s σ (T + 1) p =
      ddpmSamplingMap s σ T
        (ddpmSamplingStep s σ (T + 1) p.1 (p.2 0), fun i : Fin T ↦ p.2 i.succ) := rfl

/-- Measurability of `ddpmSamplingMap s σ T` whenever `x ↦ s x t` is measurable for all
`1 ≤ t ≤ T`. -/
theorem measurable_ddpmSamplingMap (s : E → ℕ → E) (σ : ℕ → ℝ) :
    ∀ {T : ℕ}, (∀ t ∈ Finset.Icc 1 T, Measurable (fun x ↦ s x t)) →
      Measurable (ddpmSamplingMap (E := E) s σ T)
  | 0, _ => measurable_fst
  | T + 1, hs => by
    have hsT1 : Measurable (fun x ↦ s x (T + 1)) :=
      hs (T + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos T, le_rfl⟩)
    have hsT : ∀ t ∈ Finset.Icc 1 T, Measurable (fun x ↦ s x t) := fun t ht ↦
      hs t (Finset.Icc_subset_Icc_right (Nat.le_succ T) ht)
    have hstep : Measurable (fun p : E × (Fin (T + 1) → E) ↦
        (ddpmSamplingStep s σ (T + 1) p.1 (p.2 0), fun i : Fin T ↦ p.2 i.succ)) := by
      refine Measurable.prodMk ?_ (measurable_pi_iff.mpr fun i ↦
        (measurable_pi_apply i.succ).comp measurable_snd)
      have h1 : Measurable (fun p : E × (Fin (T + 1) → E) ↦
          p.1 + σ (T + 1) • s p.1 (T + 1)) :=
        measurable_fst.add ((hsT1.comp measurable_fst).const_smul (σ (T + 1)))
      have h2 : Measurable (fun p : E × (Fin (T + 1) → E) ↦ σ (T + 1) • p.2 0) :=
        ((measurable_pi_apply (0 : Fin (T + 1))).comp measurable_snd).const_smul (σ (T + 1))
      exact h1.add h2
    exact (measurable_ddpmSamplingMap s σ hsT).comp hstep

/-- Pushing the joint noise law `pT.prod (Measure.pi fun _ : Fin T ↦ stdGaussian E)` forward
along `ddpmSamplingMap s σ T` equals `ddpmMarginalLikelihood pT s σ T`. -/
theorem map_ddpmSamplingMap (pT : Measure E) (s : E → ℕ → E) (σ : ℕ → ℝ) :
    ∀ {T : ℕ}, (∀ t ∈ Finset.Icc 1 T, Measurable (fun x ↦ s x t)) →
      (pT.prod (Measure.pi fun _ : Fin T ↦ stdGaussian E)).map (ddpmSamplingMap s σ T) =
        ddpmMarginalLikelihood pT s σ T
  | 0, _ => by
    rw [ddpmMarginalLikelihood_zero]
    change (pT.prod (Measure.pi fun _ : Fin 0 ↦ stdGaussian E)).map Prod.fst = pT
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  | T + 1, hs => by
    have hsT1 : Measurable (fun x ↦ s x (T + 1)) :=
      hs (T + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos T, le_rfl⟩)
    have hsT : ∀ t ∈ Finset.Icc 1 T, Measurable (fun x ↦ s x t) := fun t ht ↦
      hs t (Finset.Icc_subset_Icc_right (Nat.le_succ T) ht)
    let eFin : (Fin (T + 1) → E) ≃ᵐ E × (Fin T → E) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T + 1) ↦ E) 0
    have heFin_mp : MeasurePreserving eFin
        (Measure.pi fun _ : Fin (T + 1) ↦ stdGaussian E)
        ((stdGaussian E).prod (Measure.pi fun _ : Fin T ↦ stdGaussian E)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (T + 1) ↦ stdGaussian E) 0
    let eWrap : E × (Fin (T + 1) → E) ≃ᵐ (E × E) × (Fin T → E) :=
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl E) eFin).trans
        MeasurableEquiv.prodAssoc.symm
    have heWrap_map :
        (pT.prod (Measure.pi fun _ : Fin (T + 1) ↦ stdGaussian E)).map eWrap =
          (pT.prod (stdGaussian E)).prod (Measure.pi fun _ : Fin T ↦ stdGaussian E) := by
      have hm1 : (pT.prod (Measure.pi fun _ : Fin (T + 1) ↦ stdGaussian E)).map
          (MeasurableEquiv.prodCongr (MeasurableEquiv.refl E) eFin) =
          pT.prod ((stdGaussian E).prod (Measure.pi fun _ : Fin T ↦ stdGaussian E)) := by
        rw [show ⇑(MeasurableEquiv.prodCongr (MeasurableEquiv.refl E) eFin) = Prod.map id eFin
              from rfl,
          ← Measure.map_prod_map pT (Measure.pi fun _ : Fin (T + 1) ↦ stdGaussian E)
            measurable_id eFin.measurable, Measure.map_id, heFin_mp.map_eq]
      rw [show (eWrap : E × (Fin (T + 1) → E) → (E × E) × (Fin T → E)) =
          MeasurableEquiv.prodAssoc.symm ∘
            (MeasurableEquiv.prodCongr (MeasurableEquiv.refl E) eFin) from rfl,
        ← Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable (by fun_prop), hm1,
        map_prodAssoc_symm]
    let gStep : E × E → E := fun q ↦ q.1 + σ (T + 1) • s q.1 (T + 1) + σ (T + 1) • q.2
    have hgStep : Measurable gStep :=
      (measurable_fst.add ((hsT1.comp measurable_fst).const_smul (σ (T + 1)))).add
        (measurable_snd.const_smul (σ (T + 1)))
    have hcomp_fun : ddpmSamplingMap s σ (T + 1) =
        ddpmSamplingMap s σ T ∘ (Prod.map gStep id) ∘ eWrap := by
      ext ⟨x, ε⟩
      change ddpmSamplingMap s σ T
          (ddpmSamplingStep s σ (T + 1) x (ε 0), fun i : Fin T ↦ ε i.succ) =
        ddpmSamplingMap s σ T (gStep (x, eFin ε |>.1), (eFin ε).2)
      rfl
    have hm_samp : Measurable (ddpmSamplingMap (E := E) s σ T) :=
      measurable_ddpmSamplingMap s σ hsT
    rw [hcomp_fun,
      ← Measure.map_map hm_samp ((hgStep.prodMap measurable_id).comp eWrap.measurable),
      ← Measure.map_map (hgStep.prodMap measurable_id) eWrap.measurable,
      heWrap_map, ← Measure.map_prod_map (pT.prod (stdGaussian E))
        (Measure.pi fun _ : Fin T ↦ stdGaussian E) hgStep measurable_id,
      Measure.map_id, ← ddpmReverseKernel_comp_of_measurable pT s σ hsT1,
      map_ddpmSamplingMap (ddpmReverseKernel s σ (T + 1) ∘ₘ pT) s σ hsT,
      ← ddpmMarginalLikelihood_succ]

end ReverseChain

section Tweedie

section TweedieDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Tweedie denoising estimate $\vec{x}_{0|t} = \frac{1}{\sqrt{\bar{\alpha}(t)}}
\bigl(\vec{x}_t + (1 - \bar{\alpha}(t))\, s(\vec{x}_t, t)\bigr)$. -/
@[expose]
def tweedieEstimate (s : E → ℕ → E) (β : ℕ → ℝ) (t : ℕ) (x : E) : E :=
  (√(alphaBar β t))⁻¹ • (x + (1 - alphaBar β t) • s x t)

/-- Defining formula for `tweedieEstimate`. -/
theorem tweedieEstimate_def (s : E → ℕ → E) (β : ℕ → ℝ) (t : ℕ) (x : E) :
    tweedieEstimate s β t x = (√(alphaBar β t))⁻¹ • (x + (1 - alphaBar β t) • s x t) := rfl

/-- At `t = 0`, `tweedieEstimate` returns `x` identically. -/
@[simp]
theorem tweedieEstimate_zero (s : E → ℕ → E) (β : ℕ → ℝ) (x : E) :
    tweedieEstimate s β 0 x = x := by
  simp [tweedieEstimate_def]

/-- Under a vanishing score `s = 0`, `tweedieEstimate` scales `x` by `(√(alphaBar β t))⁻¹`. -/
@[simp]
theorem tweedieEstimate_zero_score (β : ℕ → ℝ) (t : ℕ) (x : E) :
    tweedieEstimate (fun _ _ ↦ (0 : E)) β t x = (√(alphaBar β t))⁻¹ • x := by
  simp [tweedieEstimate_def]

end TweedieDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exact Tweedie identity: when `0 < alphaBar β t < 1` and `s x t` equals the smoothed score
`∇ (fun y ↦ Real.log (ouSmoothedPDF P √(1 - alphaBar β t) y)) x`, `tweedieEstimate s β t x`
equals the posterior mean `∫ x₀, x₀ ∂(ouReverseKernel P √(1 - alphaBar β t) x)`. -/
theorem tweedieEstimate_eq_integral_ouReverseKernel (P : Measure E) [IsFiniteMeasure P]
    [NeZero P] {s : E → ℕ → E} {β : ℕ → ℝ} {t : ℕ} {x : E}
    (ha₀ : 0 < alphaBar β t) (ha₁ : alphaBar β t < 1)
    (hs : s x t = ∇ (fun y ↦ Real.log (ouSmoothedPDF P √(1 - alphaBar β t) y)) x) :
    tweedieEstimate s β t x = ∫ x₀, x₀ ∂(ouReverseKernel P √(1 - alphaBar β t) x) := by
  let a := alphaBar β t
  let σ := √(1 - a)
  have h1a : 0 < 1 - a := sub_pos.mpr ha₁
  have hσ₀ : 0 < σ := Real.sqrt_pos.mpr h1a
  have hσ₁ : σ ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
  have hσ_sq : σ ^ 2 = 1 - a := Real.sq_sqrt h1a.le
  have h1_σ : √(1 - σ ^ 2) = √a := by rw [hσ_sq, sub_sub_cancel]
  have hgrad := ProbabilityTheory.gradient_log_ouSmoothedPDF_eq_ouReverseKernel P hσ₀ hσ₁ x
  change s x t = ∇ (fun y ↦ Real.log (ouSmoothedPDF P σ y)) x at hs
  rw [tweedieEstimate_def, hs, hgrad]
  change (√a)⁻¹ • (x + (1 - a) • (-(σ ^ 2)⁻¹ • x + (√(1 - σ ^ 2) / σ ^ 2) •
      ∫ x₀, x₀ ∂(ouReverseKernel P σ x))) = ∫ x₀, x₀ ∂(ouReverseKernel P σ x)
  rw [h1_σ, hσ_sq]
  simp only [smul_add, smul_smul]
  have ha_sqrt_pos : 0 < √a := Real.sqrt_pos.mpr ha₀
  have hc1 : (√a)⁻¹ * ((1 - a) * -(1 - a)⁻¹) = -(√a)⁻¹ := by
    field_simp [h1a.ne']
  have hc2 : (√a)⁻¹ * ((1 - a) * (√a / (1 - a))) = 1 := by
    field_simp [h1a.ne', ha_sqrt_pos.ne']
  rw [hc1, hc2, one_smul, neg_smul, ← add_assoc, add_neg_cancel, zero_add]

/-- Almost-everywhere Tweedie identity under `ddpmMarginal P β t` in terms of Mathlib's
`condDistrib`: using the smoothed score `∇ log (ouSmoothedPDF P √(1 - alphaBar β t) ·)`,
`tweedieEstimate` agrees `ddpmMarginal P β t`-almost everywhere with the conditional expectation
of `Prod.fst` given `ouPerturb √(1 - alphaBar β t)`. -/
theorem tweedieEstimate_ae_eq_condDistrib (P : Measure E) [IsProbabilityMeasure P]
    {β : ℕ → ℝ} {t : ℕ} (hβ : ∀ j ∈ Finset.Icc 1 t, β j ∈ Set.Icc 0 1)
    (ha₀ : 0 < alphaBar β t) (ha₁ : alphaBar β t < 1) :
    (fun x ↦ tweedieEstimate
        (fun y _ ↦ ∇ (fun z ↦ Real.log (ouSmoothedPDF P √(1 - alphaBar β t) z)) y) β t x)
      =ᵐ[ddpmMarginal P β t]
      fun x ↦ ∫ x₀, x₀ ∂(condDistrib Prod.fst (ouPerturb √(1 - alphaBar β t))
        (P.prod (stdGaussian E)) x) := by
  have h1a_nn : 0 ≤ 1 - alphaBar β t := sub_nonneg.mpr ha₁.le
  have hσ₀ : 0 ≤ √(1 - alphaBar β t) := Real.sqrt_nonneg _
  have hσ₁ : √(1 - alphaBar β t) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
  rw [ddpmMarginal_eq_ouLaw P hβ]
  filter_upwards [ProbabilityTheory.condDistrib_fst_ouPerturb_ae_eq P hσ₀ hσ₁] with x hx
  rw [hx]
  exact tweedieEstimate_eq_integral_ouReverseKernel P ha₀ ha₁ rfl

/-- Almost-everywhere Tweedie identity for an arbitrary score function `s` agreeing
`ddpmMarginal P β t`-almost everywhere with the smoothed score at step `t`. -/
theorem tweedieEstimate_ae_eq_condDistrib_of_eq (P : Measure E) [IsProbabilityMeasure P]
    {s : E → ℕ → E} {β : ℕ → ℝ} {t : ℕ}
    (hβ : ∀ j ∈ Finset.Icc 1 t, β j ∈ Set.Icc 0 1)
    (ha₀ : 0 < alphaBar β t) (ha₁ : alphaBar β t < 1)
    (hs : ∀ᵐ x ∂ddpmMarginal P β t,
      s x t = ∇ (fun y ↦ Real.log (ouSmoothedPDF P √(1 - alphaBar β t) y)) x) :
    (fun x ↦ tweedieEstimate s β t x) =ᵐ[ddpmMarginal P β t]
      fun x ↦ ∫ x₀, x₀ ∂(condDistrib Prod.fst (ouPerturb √(1 - alphaBar β t))
        (P.prod (stdGaussian E)) x) := by
  filter_upwards [hs, tweedieEstimate_ae_eq_condDistrib P hβ ha₀ ha₁] with x hsx htx
  rw [← htx, tweedieEstimate_def, tweedieEstimate_def, hsx]

/-- Closed-form Tweedie denoising recovery for `stdGaussian E`: with the exact score of
`ouSmoothedPDF (stdGaussian E) √(1 - alphaBar β t)`, `tweedieEstimate` equals
`√(alphaBar β t) • x`. -/
theorem tweedieEstimate_stdGaussian {β : ℕ → ℝ} {t : ℕ}
    (ha₀ : 0 < alphaBar β t) (ha₁ : alphaBar β t ≤ 1) (x : E) :
    tweedieEstimate
        (fun y _ ↦ ∇ (fun z ↦ Real.log (ouSmoothedPDF (stdGaussian E) √(1 - alphaBar β t) z)) y)
        β t x =
      √(alphaBar β t) • x := by
  rcases ha₁.eq_or_lt with h1 | hlt
  · simp [tweedieEstimate_def, h1]
  · have hσ₀ : 0 < √(1 - alphaBar β t) := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
    have hσ₁ : √(1 - alphaBar β t) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
    rw [tweedieEstimate_eq_integral_ouReverseKernel (stdGaussian E) ha₀ hlt rfl,
      ProbabilityTheory.integral_id_ouReverseKernel_stdGaussian hσ₀ hσ₁ x,
      Real.sq_sqrt (sub_nonneg.mpr ha₁), sub_sub_cancel]

end Tweedie

end Papers.arxiv_2508_12361
