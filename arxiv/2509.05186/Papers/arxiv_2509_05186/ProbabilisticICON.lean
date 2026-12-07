module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin J. Zhang, Siting Liu, Stanley J.
   Osher, Markos A. Katsoulakis, "Probabilistic operator learning: generative modeling and
   uncertainty quantification for foundation models of differential equations", arXiv:2509.05186
   (v2), https://arxiv.org/abs/2509.05186v2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Kernel.CondExpKernel
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Posterior
public import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Probabilistic Formulation of In-Context Operator Learning and Implicit Bayesian Inference

This module formalizes Section 3 of Benjamin J. Zhang, Siting Liu, Stanley J. Osher, and
Markos A. Katsoulakis, *"Probabilistic operator learning: generative modeling and uncertainty
quantification for foundation models of differential equations"* (`arXiv:2509.05186v2`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_05186.jointParamCondQoI`, `Papers.arxiv_2509_05186.marginalCondQoI`:
  joint parameter-condition-QoI measure $\mathbb{P}_{\alpha, y, z}$ and marginal condition-QoI
  measure $\mathbb{P}_{y, z}$, with marginal projections and forward-inverse exchange symmetry.
- `Papers.arxiv_2509_05186.iconEmpiricalMSE`, `Papers.arxiv_2509_05186.iconPopulationMSE`,
  `Papers.arxiv_2509_05186.integral_iconEmpiricalMSE_pi`: empirical and population ICON
  least-squares objectives and Monte Carlo unbiasedness under i.i.d. prompt-target sampling.
- `Papers.arxiv_2509_05186.pairGivenParamKernel`,
  `Papers.arxiv_2509_05186.demosGivenParamKernel`,
  `Papers.arxiv_2509_05186.promptGivenParamKernel`,
  `Papers.arxiv_2509_05186.promptQueryGivenParamKernel`,
  `Papers.arxiv_2509_05186.iconParamJointMeasure`,
  `Papers.arxiv_2509_05186.iconJointMeasure`,
  `Papers.arxiv_2509_05186.iconPromptMeasure`,
  `Papers.arxiv_2509_05186.iconCondKernel`,
  `Papers.arxiv_2509_05186.iconRegressionOp`: conditional kernels and joint/marginal/conditional
  distributions for in-context operator networks, and the conditional expectation operator
  $\mathcal{T}^\star$.
- `Papers.arxiv_2509_05186.condExp_mse_pythagorean`,
  `Papers.arxiv_2509_05186.condExp_mse_le`,
  `Papers.arxiv_2509_05186.condExp_mse_eq_iff_ae_eq`,
  `Papers.arxiv_2509_05186.condExp_is_unique_mse_minimizer`,
  `Papers.arxiv_2509_05186.iconRegressionOp_comp_fst_ae_eq_condExp`,
  `Papers.arxiv_2509_05186.iconPopulationMSE_pythagorean`,
  `Papers.arxiv_2509_05186.iconPopulationMSE_iconRegressionOp_le`,
  `Papers.arxiv_2509_05186.iconPopulationMSE_eq_iff_ae_eq`,
  `Papers.arxiv_2509_05186.classicalOptimalOp`,
  `Papers.arxiv_2509_05186.classicalPopulationMSE_le`,
  `Papers.arxiv_2509_05186.classicalPopulationMSE_eq_iff_ae_eq`: Hilbert-space $L^2$
  conditional expectation optimality and uniqueness for ICON and classical operator learning.
- `Papers.arxiv_2509_05186.paramDemosJointMeasure`,
  `Papers.arxiv_2509_05186.paramPosteriorKernel`,
  `Papers.arxiv_2509_05186.bayesPredictiveOfPosterior`,
  `Papers.arxiv_2509_05186.posteriorPredictiveKernel`,
  `Papers.arxiv_2509_05186.iconJointMeasure_eq_compProd_posteriorPredictiveKernel`,
  `Papers.arxiv_2509_05186.posteriorPredictiveKernel_ae_eq_iconCondKernel`,
  `Papers.arxiv_2509_05186.iconRegressionOp_iconCondKernel_ae_eq_posteriorPredictive`,
  `Papers.arxiv_2509_05186.iconJointMeasure_map_of_factor`,
  `Papers.arxiv_2509_05186.posteriorPredictiveKernel_map_ae_eq_iconCondKernel_of_factor`,
  `Papers.arxiv_2509_05186.exists_iconJointMeasure_ne_independent_marginal`: Bayesian parameter
  posterior, posterior predictive equivalence with the ICON conditional distribution, latent
  re-parametrization invariance, and non-i.i.d. coupling witness.

## Source correspondence

- `plaindraft.tex`, Section 3 (`\label{sec:probicon}`, lines
  271–452):
  - Equations (286), and Remark `\label{rmk:probopinf}`:
    `jointParamCondQoI`, `marginalCondQoI`, `fst_jointParamCondQoI`, `fst_marginalCondQoI`,
    `map_swap_marginalCondQoI_involutive`, `iconEmpiricalMSE`, `iconPopulationMSE`,
    `integral_iconEmpiricalMSE_pi`.
  - Equations `\label{eq:jointparamex}`, and Theorem
    `\label{thm:ICON_conditional}`: `pairGivenParamKernel`, `demosGivenParamKernel`,
    `promptGivenParamKernel`, `promptQueryGivenParamKernel`, `iconParamJointMeasure`,
    `iconJointMeasure`, `iconPromptMeasure`, `iconCondKernel`, `iconRegressionOp`,
    `condExp_mse_pythagorean`, `condExp_mse_le`, `condExp_mse_eq_iff_ae_eq`,
    `condExp_is_unique_mse_minimizer`, `iconRegressionOp_comp_fst_ae_eq_condExp`,
    `iconPopulationMSE_pythagorean`, `iconPopulationMSE_iconRegressionOp_le`,
    `iconPopulationMSE_eq_iff_ae_eq`, `classicalOptimalOp`, `classicalPopulationMSE_le`,
    `classicalPopulationMSE_eq_iff_ae_eq`.
  - Subsection 3.3: `paramDemosJointMeasure`, `paramPosteriorKernel`,
    `bayesPredictiveOfPosterior`, `posteriorPredictiveKernel`,
    `iconJointMeasure_eq_compProd_posteriorPredictiveKernel`,
    `posteriorPredictiveKernel_ae_eq_iconCondKernel`,
    `iconRegressionOp_iconCondKernel_ae_eq_posteriorPredictive`,
    `pairGivenParamKernel_comap_of_factor`, `demosGivenParamKernel_comap_of_factor`,
    `iconJointMeasure_map_of_factor`, `iconCondKernel_map_of_factor`,
    `posteriorPredictiveKernel_map_ae_eq_iconCondKernel_of_factor`,
    `exists_iconJointMeasure_ne_independent_marginal`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2509_05186

/-! ### Subsection 3.1: Data-Generating Distributions and ICON Least-Squares Objective -/

section TrainingDataAndObjective

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Joint data-generating distribution
$\mathbb{P}_{\alpha, y, z} = (\mathbb{P}_\alpha \otimes \mathbb{P}_y) \otimes_{\mathrm{m}}
\mathbb{P}_{z \mid y, \alpha}$ of operator parameters $\alpha \in A$, conditions $y \in Y$, and
quantities of interest $z \in Z$. -/
noncomputable def jointParamCondQoI (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) : Measure ((A × Y) × Z) :=
  (P_α.prod P_y) ⊗ₘ P_z

theorem jointParamCondQoI_def (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) :
    jointParamCondQoI P_α P_y P_z = (P_α.prod P_y) ⊗ₘ P_z := rfl

instance isFiniteMeasure_jointParamCondQoI (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsFiniteKernel P_z] :
    IsFiniteMeasure (jointParamCondQoI P_α P_y P_z) := by
  rw [jointParamCondQoI]; infer_instance

/-- When $\mathbb{P}_\alpha$ and $\mathbb{P}_y$ are probability measures and
$\mathbb{P}_{z \mid y, \alpha}$ is a Markov kernel, `jointParamCondQoI P_α P_y P_z` is a
probability measure. -/
instance isProbabilityMeasure_jointParamCondQoI (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) [IsProbabilityMeasure P_α] [IsProbabilityMeasure P_y]
    [IsMarkovKernel P_z] : IsProbabilityMeasure (jointParamCondQoI P_α P_y P_z) := by
  rw [jointParamCondQoI]; infer_instance

/-- The $(A \times Y)$-marginal of `jointParamCondQoI P_α P_y P_z` is
$\mathbb{P}_\alpha \otimes \mathbb{P}_y$. -/
@[simp]
theorem fst_jointParamCondQoI (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    [SFinite P_α] [SFinite P_y] [IsMarkovKernel P_z] :
    (jointParamCondQoI P_α P_y P_z).fst = P_α.prod P_y := by
  rw [jointParamCondQoI, Measure.fst_compProd]

/-- Marginal condition-QoI distribution $\mathbb{P}_{y, z}$ on $Y \times Z$ obtained by omitting
the operator parameter $\alpha \in A$ from `jointParamCondQoI P_α P_y P_z`. -/
noncomputable def marginalCondQoI (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) : Measure (Y × Z) :=
  (jointParamCondQoI P_α P_y P_z).map (fun p ↦ (p.1.2, p.2))

theorem marginalCondQoI_def (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) :
    marginalCondQoI P_α P_y P_z =
      (jointParamCondQoI P_α P_y P_z).map (fun p ↦ (p.1.2, p.2)) := rfl

/-- When $\mathbb{P}_\alpha$ and $\mathbb{P}_y$ are probability measures and
$\mathbb{P}_{z \mid y, \alpha}$ is a Markov kernel, `marginalCondQoI P_α P_y P_z` is a
probability measure. -/
instance isProbabilityMeasure_marginalCondQoI (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) [IsProbabilityMeasure P_α] [IsProbabilityMeasure P_y]
    [IsMarkovKernel P_z] : IsProbabilityMeasure (marginalCondQoI P_α P_y P_z) :=
  ⟨by rw [marginalCondQoI, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- The condition marginal ($Y$-marginal) of `marginalCondQoI P_α P_y P_z` equals $\mathbb{P}_y$. -/
@[simp]
theorem fst_marginalCondQoI (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    [IsProbabilityMeasure P_α] [SFinite P_y] [IsMarkovKernel P_z] :
    (marginalCondQoI P_α P_y P_z).fst = P_y := by
  rw [marginalCondQoI, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
  have hcomp : (Prod.fst ∘ fun p : (A × Y) × Z ↦ (p.1.2, p.2)) = Prod.snd ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map measurable_snd measurable_fst, ← Measure.fst, ← Measure.snd,
    fst_jointParamCondQoI, Measure.snd_prod]

/-- Forward-inverse exchange symmetry: pushing `marginalCondQoI P_α P_y P_z` forward along
`Prod.swap : Y × Z → Z × Y` yields a probability measure on $Z \times Y$. -/
instance isProbabilityMeasure_map_swap_marginalCondQoI (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) [IsProbabilityMeasure P_α] [IsProbabilityMeasure P_y]
    [IsMarkovKernel P_z] : IsProbabilityMeasure ((marginalCondQoI P_α P_y P_z).map Prod.swap) :=
  ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Forward-inverse coordinate exchange on `marginalCondQoI P_α P_y P_z` is involutive. -/
@[simp]
theorem map_swap_marginalCondQoI_involutive (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) :
    ((marginalCondQoI P_α P_y P_z).map Prod.swap).map Prod.swap =
      marginalCondQoI P_α P_y P_z := by
  rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]

/-- Under forward-inverse coordinate exchange, the second marginal of the swapped condition-QoI
distribution recovers $\mathbb{P}_y$. -/
theorem snd_map_swap_marginalCondQoI (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) [IsProbabilityMeasure P_α] [SFinite P_y] [IsMarkovKernel P_z] :
    ((marginalCondQoI P_α P_y P_z).map Prod.swap).snd = P_y := by
  rw [Measure.snd_map_swap, fst_marginalCondQoI]

omit [MeasurableSpace Y] [MeasurableSpace Z] in
/-- Empirical mean-squared error training objective for an in-context operator
$\mathcal{T} : Y \times (\mathrm{Fin}\;N \to Y \times Z) \to Z$ on $M$ prompt-target samples. -/
noncomputable def iconEmpiricalMSE [NormedAddCommGroup Z] {N M : ℕ}
    (T : Y × (Fin N → Y × Z) → Z) (samples : Fin M → (Y × (Fin N → Y × Z)) × Z) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, ‖(samples m).2 - T (samples m).1‖ ^ 2

omit [MeasurableSpace Y] [MeasurableSpace Z] in
theorem iconEmpiricalMSE_def [NormedAddCommGroup Z] {N M : ℕ}
    (T : Y × (Fin N → Y × Z) → Z) (samples : Fin M → (Y × (Fin N → Y × Z)) × Z) :
    iconEmpiricalMSE T samples =
      (M : ℝ)⁻¹ * ∑ m : Fin M, ‖(samples m).2 - T (samples m).1‖ ^ 2 := rfl

omit [MeasurableSpace Y] [MeasurableSpace Z] in
/-- The empirical least-squares training loss `iconEmpiricalMSE` is nonnegative. -/
theorem iconEmpiricalMSE_nonneg [NormedAddCommGroup Z] {N M : ℕ}
    (T : Y × (Fin N → Y × Z) → Z) (samples : Fin M → (Y × (Fin N → Y × Z)) × Z) :
    0 ≤ iconEmpiricalMSE T samples :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Population mean-squared error of an in-context operator
$\mathcal{T} : Y \times (\mathrm{Fin}\;N \to Y \times Z) \to Z$ under a joint prompt-target
measure $Q$ on $(Y \times (Y \times Z)^N) \times Z$. -/
noncomputable def iconPopulationMSE [NormedAddCommGroup Z] {N : ℕ}
    (Q : Measure ((Y × (Fin N → Y × Z)) × Z)) (T : Y × (Fin N → Y × Z) → Z) : ℝ :=
  ∫ p, ‖p.2 - T p.1‖ ^ 2 ∂Q

theorem iconPopulationMSE_def [NormedAddCommGroup Z] {N : ℕ}
    (Q : Measure ((Y × (Fin N → Y × Z)) × Z)) (T : Y × (Fin N → Y × Z) → Z) :
    iconPopulationMSE Q T = ∫ p, ‖p.2 - T p.1‖ ^ 2 ∂Q := rfl

/-- The population mean-squared error `iconPopulationMSE` is nonnegative. -/
theorem iconPopulationMSE_nonneg [NormedAddCommGroup Z] {N : ℕ}
    (Q : Measure ((Y × (Fin N → Y × Z)) × Z)) (T : Y × (Fin N → Y × Z) → Z) :
    0 ≤ iconPopulationMSE Q T :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Monte Carlo unbiasedness of the empirical ICON least-squares objective: for $M \ne 0$ i.i.d.
prompt-target samples drawn from a probability measure $Q$, the expected value of
`iconEmpiricalMSE T` under $Q^{\otimes M}$ equals `iconPopulationMSE Q T`. -/
theorem integral_iconEmpiricalMSE_pi [NormedAddCommGroup Z] {N M : ℕ} (hM : M ≠ 0)
    (Q : Measure ((Y × (Fin N → Y × Z)) × Z)) [IsProbabilityMeasure Q]
    (T : Y × (Fin N → Y × Z) → Z)
    (h_int : Integrable (fun p : (Y × (Fin N → Y × Z)) × Z ↦ ‖p.2 - T p.1‖ ^ 2) Q) :
    ∫ samples, iconEmpiricalMSE T samples ∂(Measure.pi fun _ : Fin M ↦ Q) =
      iconPopulationMSE Q T := by
  let g : (Y × (Fin N → Y × Z)) × Z → ℝ := fun p ↦ ‖p.2 - T p.1‖ ^ 2
  have hg_eval_int : ∀ m : Fin M,
      Integrable (fun samples : Fin M → (Y × (Fin N → Y × Z)) × Z ↦ g (samples m))
        (Measure.pi fun _ : Fin M ↦ Q) := fun m ↦
    (measurePreserving_eval (fun _ : Fin M ↦ Q) m).integrable_comp_of_integrable h_int
  have hg_eval_eq : ∀ m : Fin M,
      ∫ samples, g (samples m) ∂(Measure.pi fun _ : Fin M ↦ Q) = iconPopulationMSE Q T :=
    fun m ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin M ↦ Q) m
      have hmap := integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ h_int.aestronglyMeasurable)
      rw [hmp.map_eq] at hmap
      exact hmap.symm
  unfold iconEmpiricalMSE
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun m _ ↦ hg_eval_int m)]
  simp_rw [hg_eval_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM), one_mul]

end TrainingDataAndObjective

/-! ### Subsection 3.2: Probability Measures of ICON and $L^2$ Conditional Expectation Optimality -/

section ICONProbabilityMeasures

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Conditional distribution kernel $\mathbb{P}_{y, z}(\cdot \mid \alpha)$ of a single
condition-QoI pair $(y, z) \in Y \times Z$ given an operator parameter $\alpha \in A$. -/
noncomputable def pairGivenParamKernel (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) : Kernel A (Y × Z) :=
  (Kernel.const A P_y) ⊗ₖ P_z

theorem pairGivenParamKernel_def (P_y : Measure Y) (P_z : Kernel (A × Y) Z) :
    pairGivenParamKernel P_y P_z = (Kernel.const A P_y) ⊗ₖ P_z := rfl

instance isSFiniteKernel_pairGivenParamKernel (P_y : Measure Y) (P_z : Kernel (A × Y) Z) :
    IsSFiniteKernel (pairGivenParamKernel P_y P_z) := by
  rw [pairGivenParamKernel]; infer_instance

instance isFiniteKernel_pairGivenParamKernel (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    [IsFiniteMeasure P_y] [IsFiniteKernel P_z] :
    IsFiniteKernel (pairGivenParamKernel P_y P_z) := by
  rw [pairGivenParamKernel]; infer_instance

/-- When $\mathbb{P}_y$ is a probability measure and $\mathbb{P}_{z \mid y, \alpha}$ is a Markov
kernel, `pairGivenParamKernel P_y P_z` is a Markov kernel. -/
instance isMarkovKernel_pairGivenParamKernel (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    [IsProbabilityMeasure P_y] [IsMarkovKernel P_z] :
    IsMarkovKernel (pairGivenParamKernel P_y P_z) := by
  rw [pairGivenParamKernel]; infer_instance

/-- Fiberwise evaluation of `pairGivenParamKernel P_y P_z` at $\alpha \in A$. -/
theorem pairGivenParamKernel_apply (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    [SFinite P_y] [IsSFiniteKernel P_z] (α : A) :
    pairGivenParamKernel P_y P_z α = P_y ⊗ₘ Kernel.sectR P_z α := by
  rw [pairGivenParamKernel, Kernel.compProd_apply_eq_compProd_sectR, Kernel.const_apply]

/-- Evaluation of `pairGivenParamKernel P_y P_z` on a measurable set $s \subseteq Y \times Z$. -/
theorem pairGivenParamKernel_apply' (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    [SFinite P_y] [IsSFiniteKernel P_z] (α : A) {s : Set (Y × Z)} (hs : MeasurableSet s) :
    pairGivenParamKernel P_y P_z α s = ∫⁻ y, P_z (α, y) (Prod.mk y ⁻¹' s) ∂P_y := by
  rw [pairGivenParamKernel, Kernel.compProd_apply hs, Kernel.const_apply]

/-- Pushing `jointParamCondQoI P_α P_y P_z` forward along `MeasurableEquiv.prodAssoc` yields
`P_α ⊗ₘ pairGivenParamKernel P_y P_z`. -/
theorem map_prodAssoc_jointParamCondQoI (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) [SFinite P_α] [SFinite P_y] :
    (jointParamCondQoI P_α P_y P_z).map MeasurableEquiv.prodAssoc =
      P_α ⊗ₘ pairGivenParamKernel P_y P_z := by
  rw [jointParamCondQoI, pairGivenParamKernel, ← Measure.compProd_const, Measure.compProd_assoc']

/-- Marginalizing the parameter $\alpha \in A$ out of `P_α ⊗ₘ pairGivenParamKernel P_y P_z`
recovers `marginalCondQoI P_α P_y P_z`. -/
theorem snd_compProd_pairGivenParamKernel (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) [SFinite P_α] [SFinite P_y] :
    (P_α ⊗ₘ pairGivenParamKernel P_y P_z).snd = marginalCondQoI P_α P_y P_z := by
  rw [← map_prodAssoc_jointParamCondQoI, Measure.snd,
    Measure.map_map measurable_snd (MeasurableEquiv.measurable _)]
  rfl

/-- Composing `pairGivenParamKernel P_y P_z` with $\mathbb{P}_\alpha$ yields
`marginalCondQoI P_α P_y P_z`. -/
@[simp]
theorem pairGivenParamKernel_comp_prior (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) [SFinite P_α] [SFinite P_y] :
    pairGivenParamKernel P_y P_z ∘ₘ P_α = marginalCondQoI P_α P_y P_z := by
  rw [← Measure.snd_compProd, snd_compProd_pairGivenParamKernel]

/-- Conditional distribution kernel of $N = J - 1$ context demonstration pairs
$\{(y^j, z^j)\}_{j=1}^{J-1} \in \mathrm{Fin}\;N \to Y \times Z$ given a common parameter
$\alpha \in A$. -/
noncomputable def demosGivenParamKernel (P_y : Measure Y) (P_z : Kernel (A × Y) Z) :
    (N : ℕ) → Kernel A (Fin N → Y × Z)
  | 0 => Kernel.const A (Measure.dirac Fin.elim0)
  | N + 1 =>
    ((pairGivenParamKernel P_y P_z) ×ₖ (demosGivenParamKernel P_y P_z N)).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Y × Z) 0).symm

@[simp]
theorem demosGivenParamKernel_zero (P_y : Measure Y) (P_z : Kernel (A × Y) Z) :
    demosGivenParamKernel P_y P_z 0 = Kernel.const A (Measure.dirac Fin.elim0) := rfl

theorem demosGivenParamKernel_succ (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ) :
    demosGivenParamKernel P_y P_z (N + 1) =
      ((pairGivenParamKernel P_y P_z) ×ₖ (demosGivenParamKernel P_y P_z N)).map
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Y × Z) 0).symm := rfl

instance isSFiniteKernel_demosGivenParamKernel (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    (N : ℕ) : IsSFiniteKernel (demosGivenParamKernel P_y P_z N) := by
  induction N with
  | zero => rw [demosGivenParamKernel_zero]; infer_instance
  | succ N ih => rw [demosGivenParamKernel_succ]; infer_instance

instance isFiniteKernel_demosGivenParamKernel (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    [IsFiniteMeasure P_y] [IsFiniteKernel P_z] (N : ℕ) :
    IsFiniteKernel (demosGivenParamKernel P_y P_z N) := by
  induction N with
  | zero => rw [demosGivenParamKernel_zero]; infer_instance
  | succ N ih => rw [demosGivenParamKernel_succ]; infer_instance

/-- When $\mathbb{P}_y$ is a probability measure and $\mathbb{P}_{z \mid y, \alpha}$ is a Markov
kernel, `demosGivenParamKernel P_y P_z N` is a Markov kernel. -/
instance isMarkovKernel_demosGivenParamKernel (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    [IsProbabilityMeasure P_y] [IsMarkovKernel P_z] (N : ℕ) :
    IsMarkovKernel (demosGivenParamKernel P_y P_z N) := by
  induction N with
  | zero => rw [demosGivenParamKernel_zero]; infer_instance
  | succ N ih =>
    rw [demosGivenParamKernel_succ]
    exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.measurable _)

/-- For each $\alpha \in A$, `demosGivenParamKernel P_y P_z N α` is the $N$-fold product measure
`Measure.pi (fun _ : Fin N ↦ pairGivenParamKernel P_y P_z α)`. -/
@[simp]
theorem demosGivenParamKernel_apply (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    [IsFiniteMeasure P_y] [IsFiniteKernel P_z] (N : ℕ) (α : A) :
    demosGivenParamKernel P_y P_z N α =
      Measure.pi (fun _ : Fin N ↦ pairGivenParamKernel P_y P_z α) := by
  induction N with
  | zero =>
    rw [demosGivenParamKernel_zero, Kernel.const_apply,
      Measure.pi_of_empty (fun _ : Fin 0 ↦ pairGivenParamKernel P_y P_z α) Fin.elim0]
  | succ N ih =>
    rw [demosGivenParamKernel_succ, Kernel.map_apply _ (MeasurableEquiv.measurable _),
      Kernel.prod_apply, ih]
    exact (measurePreserving_piFinSuccAbove
      (fun _ : Fin (N + 1) ↦ pairGivenParamKernel P_y P_z α) 0).symm.map_eq

/-- Conditional distribution kernel of the ICON prompt
$(y^J, \{(y^j, z^j)\}_{j=1}^{J-1}) \in Y \times (\mathrm{Fin}\;N \to Y \times Z)$ given
$\alpha \in A$. -/
noncomputable def promptGivenParamKernel (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ) :
    Kernel A (Y × (Fin N → Y × Z)) :=
  (Kernel.const A P_y) ×ₖ (demosGivenParamKernel P_y P_z N)

theorem promptGivenParamKernel_def (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ) :
    promptGivenParamKernel P_y P_z N =
      (Kernel.const A P_y) ×ₖ (demosGivenParamKernel P_y P_z N) := rfl

instance isSFiniteKernel_promptGivenParamKernel (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    (N : ℕ) : IsSFiniteKernel (promptGivenParamKernel P_y P_z N) := by
  rw [promptGivenParamKernel]; infer_instance

instance isFiniteKernel_promptGivenParamKernel (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    [IsFiniteMeasure P_y] [IsFiniteKernel P_z] (N : ℕ) :
    IsFiniteKernel (promptGivenParamKernel P_y P_z N) := by
  rw [promptGivenParamKernel]; infer_instance

instance isMarkovKernel_promptGivenParamKernel (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    [IsProbabilityMeasure P_y] [IsMarkovKernel P_z] (N : ℕ) :
    IsMarkovKernel (promptGivenParamKernel P_y P_z N) := by
  rw [promptGivenParamKernel]; infer_instance

@[simp]
theorem promptGivenParamKernel_apply (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    [SFinite P_y] (N : ℕ) (α : A) :
    promptGivenParamKernel P_y P_z N α = P_y.prod (demosGivenParamKernel P_y P_z N α) := by
  rw [promptGivenParamKernel, Kernel.prod_apply, Kernel.const_apply]

/-- Full conditional distribution kernel of the prompt-target pair
$((y^J, \{(y^j, z^j)\}_{j=1}^{J-1}), z^J)$ given the operator parameter $\alpha \in A$. -/
noncomputable def promptQueryGivenParamKernel (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    (N : ℕ) : Kernel A ((Y × (Fin N → Y × Z)) × Z) :=
  (promptGivenParamKernel P_y P_z N) ⊗ₖ
    (P_z.comap (fun p : A × (Y × (Fin N → Y × Z)) ↦ (p.1, p.2.1))
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))

theorem promptQueryGivenParamKernel_def (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ) :
    promptQueryGivenParamKernel P_y P_z N =
      (promptGivenParamKernel P_y P_z N) ⊗ₖ
        (P_z.comap (fun p : A × (Y × (Fin N → Y × Z)) ↦ (p.1, p.2.1))
          (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) := rfl

instance isSFiniteKernel_promptQueryGivenParamKernel (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    (N : ℕ) : IsSFiniteKernel (promptQueryGivenParamKernel P_y P_z N) := by
  rw [promptQueryGivenParamKernel]; infer_instance

instance isFiniteKernel_promptQueryGivenParamKernel (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    [IsFiniteMeasure P_y] [IsFiniteKernel P_z] (N : ℕ) :
    IsFiniteKernel (promptQueryGivenParamKernel P_y P_z N) := by
  rw [promptQueryGivenParamKernel]; infer_instance

instance isMarkovKernel_promptQueryGivenParamKernel (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    [IsProbabilityMeasure P_y] [IsMarkovKernel P_z] (N : ℕ) :
    IsMarkovKernel (promptQueryGivenParamKernel P_y P_z N) := by
  rw [promptQueryGivenParamKernel]; infer_instance

@[simp]
theorem fst_promptQueryGivenParamKernel (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    [IsMarkovKernel P_z] (N : ℕ) :
    Kernel.fst (promptQueryGivenParamKernel P_y P_z N) = promptGivenParamKernel P_y P_z N := by
  rw [promptQueryGivenParamKernel, Kernel.fst_compProd]

/-- Parameter-included joint distribution $\mathbb{Q}_{\alpha, y^1, z^1, \dots, y^J, z^J}$ on
$A \times ((Y \times (\mathrm{Fin}\;N \to Y \times Z)) \times Z)$. -/
noncomputable def iconParamJointMeasure (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) : Measure (A × ((Y × (Fin N → Y × Z)) × Z)) :=
  P_α ⊗ₘ promptQueryGivenParamKernel P_y P_z N

theorem iconParamJointMeasure_def (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) :
    iconParamJointMeasure P_α P_y P_z N = P_α ⊗ₘ promptQueryGivenParamKernel P_y P_z N := rfl

instance isFiniteMeasure_iconParamJointMeasure (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) [IsFiniteMeasure P_α] [IsFiniteMeasure P_y]
    [IsFiniteKernel P_z] : IsFiniteMeasure (iconParamJointMeasure P_α P_y P_z N) := by
  rw [iconParamJointMeasure]; infer_instance

instance isProbabilityMeasure_iconParamJointMeasure (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) [IsProbabilityMeasure P_α] [IsProbabilityMeasure P_y]
    [IsMarkovKernel P_z] : IsProbabilityMeasure (iconParamJointMeasure P_α P_y P_z N) := by
  rw [iconParamJointMeasure]; infer_instance

/-- The ICON joint distribution
$\mathbb{Q}^J = \int_A \mathbb{Q}_{\alpha, y^1, z^1, \dots, y^J, z^J}(\mathrm{d}\alpha, \cdot)$ on
$(Y \times (\mathrm{Fin}\;N \to Y \times Z)) \times Z$ obtained by marginalizing out
$\alpha \in A$. -/
noncomputable def iconJointMeasure (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) : Measure ((Y × (Fin N → Y × Z)) × Z) :=
  (iconParamJointMeasure P_α P_y P_z N).snd

theorem iconJointMeasure_def (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) :
    iconJointMeasure P_α P_y P_z N = (iconParamJointMeasure P_α P_y P_z N).snd := rfl

/-- `iconJointMeasure P_α P_y P_z N` equals `promptQueryGivenParamKernel P_y P_z N ∘ₘ P_α`. -/
theorem iconJointMeasure_eq_comp (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) [SFinite P_α] :
    iconJointMeasure P_α P_y P_z N = promptQueryGivenParamKernel P_y P_z N ∘ₘ P_α := by
  rw [iconJointMeasure, iconParamJointMeasure, Measure.snd_compProd]

instance isFiniteMeasure_iconJointMeasure (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) [IsFiniteMeasure P_α] [IsFiniteMeasure P_y]
    [IsFiniteKernel P_z] : IsFiniteMeasure (iconJointMeasure P_α P_y P_z N) := by
  rw [iconJointMeasure]; infer_instance

instance isProbabilityMeasure_iconJointMeasure (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) [IsProbabilityMeasure P_α] [IsProbabilityMeasure P_y]
    [IsMarkovKernel P_z] : IsProbabilityMeasure (iconJointMeasure P_α P_y P_z N) := by
  rw [iconJointMeasure]; infer_instance

/-- Marginal distribution $\mathbb{Q}_{y^J, \{(y^j, z^j)\}_{j=1}^{J-1}}$ of the ICON prompt
$(y^J, \{(y^j, z^j)\}_{j=1}^{J-1}) \in Y \times (\mathrm{Fin}\;N \to Y \times Z)$. -/
noncomputable def iconPromptMeasure (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) : Measure (Y × (Fin N → Y × Z)) :=
  (iconJointMeasure P_α P_y P_z N).fst

theorem iconPromptMeasure_def (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) :
    iconPromptMeasure P_α P_y P_z N = (iconJointMeasure P_α P_y P_z N).fst := rfl

instance isFiniteMeasure_iconPromptMeasure (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) [IsFiniteMeasure P_α] [IsFiniteMeasure P_y]
    [IsFiniteKernel P_z] : IsFiniteMeasure (iconPromptMeasure P_α P_y P_z N) := by
  rw [iconPromptMeasure]; infer_instance

instance isProbabilityMeasure_iconPromptMeasure (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) [IsProbabilityMeasure P_α] [IsProbabilityMeasure P_y]
    [IsMarkovKernel P_z] : IsProbabilityMeasure (iconPromptMeasure P_α P_y P_z N) := by
  rw [iconPromptMeasure]; infer_instance

/-- The ICON prompt distribution equals `promptGivenParamKernel P_y P_z N ∘ₘ P_α`. -/
theorem iconPromptMeasure_eq_comp (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) [SFinite P_α] [IsMarkovKernel P_z] :
    iconPromptMeasure P_α P_y P_z N = promptGivenParamKernel P_y P_z N ∘ₘ P_α := by
  rw [iconPromptMeasure, iconJointMeasure_eq_comp, Measure.fst,
    Measure.map_comp _ _ measurable_fst, ← Kernel.fst_eq, fst_promptQueryGivenParamKernel]

/-- The ICON prompt distribution factorizes as the independent product
$\mathbb{P}_y \otimes
(\mathrm{demosGivenParamKernel}\;P_y\;P_z\;N \circ_{\mathrm{m}} \mathbb{P}_\alpha)$. -/
theorem iconPromptMeasure_eq_prod (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) [SFinite P_α] [SFinite P_y] [IsMarkovKernel P_z] :
    iconPromptMeasure P_α P_y P_z N =
      P_y.prod (demosGivenParamKernel P_y P_z N ∘ₘ P_α) := by
  rw [iconPromptMeasure_eq_comp, promptGivenParamKernel, Measure.comp_eq_comp_const_apply,
    Kernel.const_prod_comp, Kernel.prod_apply, Kernel.const_apply,
    ← Measure.comp_eq_comp_const_apply]

/-- Regular conditional distribution kernel
$\mathbb{Q}_{z^J \mid y^J, \{(y^j, z^j)\}_{j=1}^{J-1}}$ of the target $z^J \in Z$ given the prompt
$(y^J, \{(y^j, z^j)\}_{j=1}^{J-1}) \in Y \times (\mathrm{Fin}\;N \to Y \times Z)$. -/
noncomputable def iconCondKernel [StandardBorelSpace Z] [Nonempty Z]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsFiniteKernel P_z] :
    Kernel (Y × (Fin N → Y × Z)) Z :=
  (iconJointMeasure P_α P_y P_z N).condKernel

theorem iconCondKernel_def [StandardBorelSpace Z] [Nonempty Z]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsFiniteKernel P_z] :
    iconCondKernel P_α P_y P_z N = (iconJointMeasure P_α P_y P_z N).condKernel := rfl

instance isMarkovKernel_iconCondKernel [StandardBorelSpace Z] [Nonempty Z]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsFiniteKernel P_z] :
    IsMarkovKernel (iconCondKernel P_α P_y P_z N) := by
  rw [iconCondKernel]; infer_instance

/-- Disintegration of the ICON joint distribution into `iconPromptMeasure` and `iconCondKernel`. -/
@[simp]
theorem compProd_iconPromptMeasure_iconCondKernel [StandardBorelSpace Z] [Nonempty Z]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsFiniteKernel P_z] :
    iconPromptMeasure P_α P_y P_z N ⊗ₘ iconCondKernel P_α P_y P_z N =
      iconJointMeasure P_α P_y P_z N := by
  rw [iconPromptMeasure, iconCondKernel]
  exact (iconJointMeasure P_α P_y P_z N).disintegrate _

/-- Conditional expectation operator
$\mathcal{T}^\star : Y \times (\mathrm{Fin}\;N \to Y \times Z) \to Z$ associated with a predictive
kernel $\kappa$, defined by $\mathcal{T}^\star(w) = \int_Z z\,\mathrm{d}\kappa(w)(z)$. -/
noncomputable def iconRegressionOp [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : ℕ}
    (κ : Kernel (Y × (Fin N → Y × Z)) Z) (w : Y × (Fin N → Y × Z)) : Z :=
  ∫ z, z ∂(κ w)

theorem iconRegressionOp_def [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : ℕ}
    (κ : Kernel (Y × (Fin N → Y × Z)) Z) (w : Y × (Fin N → Y × Z)) :
    iconRegressionOp κ w = ∫ z, z ∂(κ w) := rfl

@[simp]
theorem iconRegressionOp_apply [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : ℕ}
    (κ : Kernel (Y × (Fin N → Y × Z)) Z) (w : Y × (Fin N → Y × Z)) :
    iconRegressionOp κ w = ∫ z, z ∂(κ w) := rfl

/-- On a second-countable Borel normed space $Z$, `iconRegressionOp κ` is strongly measurable. -/
theorem stronglyMeasurable_iconRegressionOp [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [BorelSpace Z] [SecondCountableTopology Z] {N : ℕ}
    (κ : Kernel (Y × (Fin N → Y × Z)) Z) :
    StronglyMeasurable (iconRegressionOp κ) :=
  stronglyMeasurable_id.integral_kernel

/-- Optimal classical operator learning predictor $\mathcal{S}^\star : A \times Y \to Z$ when
$(\alpha, y) \in A \times Y$ are directly observed, defined by
$\mathcal{S}^\star(\alpha, y) = \int_Z z\,\mathrm{d}\mathbb{P}_{z \mid y, \alpha}(\alpha, y)(z)$. -/
noncomputable def classicalOptimalOp [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P_z : Kernel (A × Y) Z) (p : A × Y) : Z :=
  ∫ z, z ∂(P_z p)

theorem classicalOptimalOp_def [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P_z : Kernel (A × Y) Z) (p : A × Y) :
    classicalOptimalOp P_z p = ∫ z, z ∂(P_z p) := rfl

@[simp]
theorem classicalOptimalOp_apply [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (P_z : Kernel (A × Y) Z) (p : A × Y) :
    classicalOptimalOp P_z p = ∫ z, z ∂(P_z p) := rfl

/-- On a second-countable Borel normed space $Z$, `classicalOptimalOp P_z` is strongly
measurable. -/
theorem stronglyMeasurable_classicalOptimalOp [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [BorelSpace Z] [SecondCountableTopology Z] (P_z : Kernel (A × Y) Z) :
    StronglyMeasurable (classicalOptimalOp P_z) :=
  stronglyMeasurable_id.integral_kernel

end ICONProbabilityMeasures

/-! ### Hilbert-Space $L^2(m; Z)$ Least-Squares Optimality of Conditional Expectation -/

section CondExpLeastSquares

variable {Ω Z : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

private lemma memLp_two_integrable_inner {f g : Ω → Z}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hfω hgω
  rw [hfω, hgω]

variable [CompleteSpace Z] [IsFiniteMeasure μ]

/-- For a square-integrable Hilbert-space random variable $z^J \in \mathcal{L}^2(\mu; Z)$ and a
sub-$\sigma$-algebra $m \le \mathcal{M}_0$ on a finite measure space, the conditional
expectation $\mu[z^J \mid m]$ belongs to $\mathcal{L}^2(\mu; Z)$. -/
theorem memLp_two_condExp (hm : m ≤ m₀) {zJ : Ω → Z} (hzJ : MemLp zJ 2 μ) :
    MemLp (μ[zJ | m]) 2 μ :=
  (Lp.memLp (condExpL2 Z ℝ hm (hzJ.toLp zJ) : Ω →₂[μ] Z)).ae_eq
    (hzJ.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm)

/-- Hilbert-space $L^2(m; Z)$ Pythagorean decomposition for the mean-squared error around
the conditional expectation $\mu[z^J \mid m]$. -/
theorem condExp_mse_pythagorean (hm : m ≤ m₀)
    {zJ T : Ω → Z} (hzJ : MemLp zJ 2 μ) (hT : MemLp T 2 μ)
    (hT_meas : AEStronglyMeasurable[m] T μ) :
    ∫ ω, ‖zJ ω - T ω‖ ^ 2 ∂μ =
      ∫ ω, ‖zJ ω - μ[zJ | m] ω‖ ^ 2 ∂μ + ∫ ω, ‖μ[zJ | m] ω - T ω‖ ^ 2 ∂μ := by
  have hzJ_cond : MemLp (μ[zJ | m]) 2 μ := memLp_two_condExp hm hzJ
  let u : Ω → Z := fun ω ↦ zJ ω - μ[zJ | m] ω
  let v : Ω → Z := fun ω ↦ μ[zJ | m] ω - T ω
  have hu : MemLp u 2 μ := hzJ.sub hzJ_cond
  have hv : MemLp v 2 μ := hzJ_cond.sub hT
  have hv_meas : AEStronglyMeasurable[m] v μ :=
    AEStronglyMeasurable.sub (m := m) stronglyMeasurable_condExp.aestronglyMeasurable hT_meas
  have hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ := hu.integrable_norm_pow two_ne_zero
  have hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ := hv.integrable_norm_pow two_ne_zero
  have huv_int : Integrable (fun ω ↦ ⟪u ω, v ω⟫) μ := memLp_two_integrable_inner hu hv
  have horth : ∫ ω, ⟪u ω, v ω⟫ ∂μ = 0 := by
    have h_sub : (fun ω ↦ ⟪u ω, v ω⟫) =
        fun ω ↦ ⟪zJ ω, v ω⟫ - ⟪μ[zJ | m] ω, v ω⟫ := by
      ext ω
      exact inner_sub_left (zJ ω) (μ[zJ | m] ω) (v ω)
    rw [h_sub, integral_sub (memLp_two_integrable_inner hzJ hv)
        (memLp_two_integrable_inner hzJ_cond hv),
      ProbabilityTheory.integral_condExp_inner_eq hm hzJ hv hv_meas, sub_self]
  have hpoint : ∀ ω, ‖zJ ω - T ω‖ ^ 2 = (‖u ω‖ ^ 2 + 2 * ⟪u ω, v ω⟫) + ‖v ω‖ ^ 2 := fun ω ↦ by
    have hsplit : zJ ω - T ω = u ω + v ω := by simp [u, v]
    rw [hsplit, norm_add_sq_real]
  simp_rw [hpoint]
  rw [integral_add (f := fun ω ↦ ‖u ω‖ ^ 2 + 2 * ⟪u ω, v ω⟫) (g := fun ω ↦ ‖v ω‖ ^ 2)
      (hu_sq.add (huv_int.const_mul 2)) hv_sq,
    integral_add (f := fun ω ↦ ‖u ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪u ω, v ω⟫)
      hu_sq (huv_int.const_mul 2),
    integral_const_mul, horth, mul_zero, add_zero]

/-- Conditional expectation least-squares inequality in $L^2(m; Z)$: for any
$z^J \in \mathcal{L}^2(\mu; Z)$ and any $m$-almost everywhere strongly measurable predictor
$T \in \mathcal{L}^2(\mu; Z)$, $\mu[z^J \mid m]$ achieves no larger mean-squared error than $T$. -/
theorem condExp_mse_le (hm : m ≤ m₀)
    {zJ T : Ω → Z} (hzJ : MemLp zJ 2 μ) (hT : MemLp T 2 μ)
    (hT_meas : AEStronglyMeasurable[m] T μ) :
    ∫ ω, ‖zJ ω - μ[zJ | m] ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖zJ ω - T ω‖ ^ 2 ∂μ := by
  rw [condExp_mse_pythagorean hm hzJ hT hT_meas]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Equality in the $L^2(m; Z)$ conditional expectation least-squares bound holds if and only
if $T = \mu[z^J \mid m]$ $\mu$-almost everywhere. -/
theorem condExp_mse_eq_iff_ae_eq (hm : m ≤ m₀)
    {zJ T : Ω → Z} (hzJ : MemLp zJ 2 μ) (hT : MemLp T 2 μ)
    (hT_meas : AEStronglyMeasurable[m] T μ) :
    ∫ ω, ‖zJ ω - T ω‖ ^ 2 ∂μ = ∫ ω, ‖zJ ω - μ[zJ | m] ω‖ ^ 2 ∂μ ↔
      T =ᵐ[μ] μ[zJ | m] := by
  have hzJ_cond : MemLp (μ[zJ | m]) 2 μ := memLp_two_condExp hm hzJ
  have hv_sq : Integrable (fun ω ↦ ‖μ[zJ | m] ω - T ω‖ ^ 2) μ :=
    (hzJ_cond.sub hT).integrable_norm_pow two_ne_zero
  rw [condExp_mse_pythagorean hm hzJ hT hT_meas, add_eq_left,
    integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hv_sq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with ω hω
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hω))).symm
  · filter_upwards [h] with ω hω
    simp [hω]

/-- Full characterization of the unique $L^2(m; Z)$ least-squares minimizer: an
$m$-measurable predictor $T \in \mathcal{L}^2(\mu; Z)$ minimizes
$\int_\Omega \|z^J - S\|_Z^2\,\mathrm{d}\mu$ over all $m$-measurable
$S \in \mathcal{L}^2(\mu; Z)$ if and only if $T = \mu[z^J \mid m]$ $\mu$-almost everywhere. -/
theorem condExp_is_unique_mse_minimizer (hm : m ≤ m₀)
    {zJ T : Ω → Z} (hzJ : MemLp zJ 2 μ) (hT : MemLp T 2 μ)
    (hT_meas : AEStronglyMeasurable[m] T μ) :
    (∀ S : Ω → Z, MemLp S 2 μ → AEStronglyMeasurable[m] S μ →
      ∫ ω, ‖zJ ω - T ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖zJ ω - S ω‖ ^ 2 ∂μ) ↔
      T =ᵐ[μ] μ[zJ | m] := by
  rw [← condExp_mse_eq_iff_ae_eq hm hzJ hT hT_meas]
  refine ⟨fun hmin ↦ le_antisymm ?_ (condExp_mse_le hm hzJ hT hT_meas), fun heq S hS hS_meas ↦ ?_⟩
  · exact hmin (μ[zJ | m]) (memLp_two_condExp hm hzJ)
      stronglyMeasurable_condExp.aestronglyMeasurable
  · rw [heq]
    exact condExp_mse_le hm hzJ hS hS_meas

end CondExpLeastSquares

/-! ### Factored ICON Operator Least-Squares Optimality and Classical Operator Learning -/

section FactoredICONOptimality

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]

/-- For any finite joint prompt-target measure $Q$ on
$(Y \times (\mathrm{Fin}\;N \to Y \times Z)) \times Z$ with integrable target coordinate
$\mathrm{Prod.snd}$, pulling back `iconRegressionOp Q.condKernel` along $\mathrm{Prod.fst}$ agrees
$Q$-almost everywhere with $Q[\mathrm{Prod.snd} \mid \sigma(\mathrm{Prod.fst})]$. -/
theorem iconRegressionOp_comp_fst_ae_eq_condExp {N : ℕ}
    (Q : Measure ((Y × (Fin N → Y × Z)) × Z)) [IsFiniteMeasure Q]
    (h_int : Integrable Prod.snd Q) :
    (fun p ↦ iconRegressionOp Q.condKernel p.1) =ᵐ[Q]
      Q[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] := by
  have h_cd : condDistrib Prod.snd Prod.fst Q =ᵐ[Q.map Prod.fst] Q.condKernel :=
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_fst measurable_snd
      (by rw [Measure.map_id']; exact (Q.disintegrate Q.condKernel).symm)
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h_cd,
    condExp_ae_eq_integral_condDistrib' measurable_fst h_int] with p hp1 hp2
  rw [iconRegressionOp, ← hp1, ← hp2]

/-- For any finite joint prompt-target measure $Q$ with
$\mathrm{Prod.snd} \in \mathcal{L}^2(Q; Z)$, `fun p ↦ iconRegressionOp Q.condKernel p.1` belongs
to $\mathcal{L}^2(Q; Z)$. -/
theorem memLp_two_iconRegressionOp_comp_fst {N : ℕ}
    (Q : Measure ((Y × (Fin N → Y × Z)) × Z)) [IsFiniteMeasure Q]
    (hzJ : MemLp Prod.snd 2 Q) :
    MemLp (fun p ↦ iconRegressionOp Q.condKernel p.1) 2 Q :=
  (memLp_two_condExp measurable_fst.comap_le hzJ).ae_eq
    (iconRegressionOp_comp_fst_ae_eq_condExp Q (hzJ.integrable one_le_two)).symm

/-- Pythagorean decomposition of the ICON population mean-squared error around
`iconRegressionOp Q.condKernel`. -/
theorem iconPopulationMSE_pythagorean {N : ℕ}
    (Q : Measure ((Y × (Fin N → Y × Z)) × Z)) [IsFiniteMeasure Q]
    (hzJ : MemLp Prod.snd 2 Q)
    (T : Y × (Fin N → Y × Z) → Z) (hT_meas : AEStronglyMeasurable T Q.fst)
    (hT : MemLp (fun p ↦ T p.1) 2 Q) :
    iconPopulationMSE Q T =
      iconPopulationMSE Q (iconRegressionOp Q.condKernel) +
        ∫ w, ‖iconRegressionOp Q.condKernel w - T w‖ ^ 2 ∂Q.fst := by
  have hT_comap : AEStronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
      (fun p : (Y × (Fin N → Y × Z)) × Z ↦ T p.1) Q :=
    hT_meas.comp_ae_measurable' measurable_fst.aemeasurable
  have hae := iconRegressionOp_comp_fst_ae_eq_condExp Q (hzJ.integrable one_le_two)
  have h_mse_star :
      iconPopulationMSE Q (iconRegressionOp Q.condKernel) =
        ∫ p, ‖p.2 - Q[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] p‖ ^ 2 ∂Q := by
    unfold iconPopulationMSE
    refine integral_congr_ae ?_
    filter_upwards [hae] with p hp
    rw [hp]
  have h_diff :
      ∫ w, ‖iconRegressionOp Q.condKernel w - T w‖ ^ 2 ∂Q.fst =
        ∫ p, ‖Q[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] p - T p.1‖ ^ 2 ∂Q := by
    have hdiff_meas : AEStronglyMeasurable
        (fun w ↦ ‖iconRegressionOp Q.condKernel w - T w‖ ^ 2) Q.fst :=
      (((stronglyMeasurable_iconRegressionOp Q.condKernel).aestronglyMeasurable.sub
        hT_meas).norm.pow 2)
    rw [Measure.fst, integral_map measurable_fst.aemeasurable hdiff_meas]
    refine integral_congr_ae ?_
    filter_upwards [hae] with p hp
    rw [hp]
  rw [iconPopulationMSE, h_mse_star, h_diff]
  exact condExp_mse_pythagorean measurable_fst.comap_le hzJ hT hT_comap

/-- Least-squares optimality of the ICON conditional expectation operator
$\mathcal{T}^\star = \mathrm{iconRegressionOp}\;Q.\mathrm{condKernel}$. -/
theorem iconPopulationMSE_iconRegressionOp_le {N : ℕ}
    (Q : Measure ((Y × (Fin N → Y × Z)) × Z)) [IsFiniteMeasure Q]
    (hzJ : MemLp Prod.snd 2 Q)
    (T : Y × (Fin N → Y × Z) → Z) (hT_meas : AEStronglyMeasurable T Q.fst)
    (hT : MemLp (fun p ↦ T p.1) 2 Q) :
    iconPopulationMSE Q (iconRegressionOp Q.condKernel) ≤ iconPopulationMSE Q T := by
  rw [iconPopulationMSE_pythagorean Q hzJ T hT_meas hT]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Uniqueness of the optimal ICON operator on the prompt distribution $Q.\mathrm{fst}$:
`iconPopulationMSE Q T = iconPopulationMSE Q (iconRegressionOp Q.condKernel)` holds if and only if
$T = \mathrm{iconRegressionOp}\;Q.\mathrm{condKernel}$ $Q.\mathrm{fst}$-almost everywhere. -/
theorem iconPopulationMSE_eq_iff_ae_eq {N : ℕ}
    (Q : Measure ((Y × (Fin N → Y × Z)) × Z)) [IsFiniteMeasure Q]
    (hzJ : MemLp Prod.snd 2 Q)
    (T : Y × (Fin N → Y × Z) → Z) (hT_meas : AEStronglyMeasurable T Q.fst)
    (hT : MemLp (fun p ↦ T p.1) 2 Q) :
    iconPopulationMSE Q T = iconPopulationMSE Q (iconRegressionOp Q.condKernel) ↔
      T =ᵐ[Q.fst] iconRegressionOp Q.condKernel := by
  have hstar_Lp : MemLp (fun p ↦ iconRegressionOp Q.condKernel p.1) 2 Q :=
    memLp_two_iconRegressionOp_comp_fst Q hzJ
  have hdiff_Lp_Q :
      Integrable (fun p : (Y × (Fin N → Y × Z)) × Z ↦
        ‖iconRegressionOp Q.condKernel p.1 - T p.1‖ ^ 2) Q :=
    (hstar_Lp.sub hT).integrable_norm_pow two_ne_zero
  have hdiff_meas : AEStronglyMeasurable
      (fun w ↦ ‖iconRegressionOp Q.condKernel w - T w‖ ^ 2) Q.fst :=
    (((stronglyMeasurable_iconRegressionOp Q.condKernel).aestronglyMeasurable.sub
      hT_meas).norm.pow 2)
  have hdiff_int :
      Integrable (fun w ↦ ‖iconRegressionOp Q.condKernel w - T w‖ ^ 2) Q.fst :=
    (integrable_map_measure hdiff_meas measurable_fst.aemeasurable).mpr hdiff_Lp_Q
  rw [iconPopulationMSE_pythagorean Q hzJ T hT_meas hT, add_eq_left,
    integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hdiff_int]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with w hw
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw))).symm
  · filter_upwards [h] with w hw
    simp [hw]

/-- For $Q_1 = \mathrm{jointParamCondQoI}\;P_\alpha\;P_y\;P_z$, the pulled-back classical optimal
operator `fun p ↦ classicalOptimalOp P_z p.1` agrees $Q_1$-almost everywhere with
$Q_1[\mathrm{Prod.snd} \mid \sigma(\mathrm{Prod.fst})]$. -/
theorem classicalOptimalOp_comp_fst_ae_eq_condExp
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsMarkovKernel P_z]
    (h_int : Integrable Prod.snd (jointParamCondQoI P_α P_y P_z)) :
    (fun p ↦ classicalOptimalOp P_z p.1) =ᵐ[jointParamCondQoI P_α P_y P_z]
      (jointParamCondQoI P_α P_y P_z)[Prod.snd |
        MeasurableSpace.comap Prod.fst inferInstance] := by
  let Q₁ := jointParamCondQoI P_α P_y P_z
  have h_cd : condDistrib Prod.snd Prod.fst Q₁ =ᵐ[Q₁.map Prod.fst] P_z :=
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_fst measurable_snd
      (by rw [Measure.map_id']; exact congrArg (· ⊗ₘ P_z) (fst_jointParamCondQoI P_α P_y P_z).symm)
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h_cd,
    condExp_ae_eq_integral_condDistrib' measurable_fst h_int] with p hp1 hp2
  rw [classicalOptimalOp, ← hp1, ← hp2]

/-- Classical operator learning least-squares optimality: `classicalOptimalOp P_z` minimizes the
population mean-squared error on `jointParamCondQoI P_α P_y P_z`. -/
theorem classicalPopulationMSE_le
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsMarkovKernel P_z]
    (hz : MemLp Prod.snd 2 (jointParamCondQoI P_α P_y P_z))
    (S : A × Y → Z) (hS_meas : AEStronglyMeasurable S (P_α.prod P_y))
    (hS : MemLp (fun p ↦ S p.1) 2 (jointParamCondQoI P_α P_y P_z)) :
    ∫ p, ‖p.2 - classicalOptimalOp P_z p.1‖ ^ 2 ∂(jointParamCondQoI P_α P_y P_z) ≤
      ∫ p, ‖p.2 - S p.1‖ ^ 2 ∂(jointParamCondQoI P_α P_y P_z) := by
  let Q₁ := jointParamCondQoI P_α P_y P_z
  have hS_comap : AEStronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
      (fun p : (A × Y) × Z ↦ S p.1) Q₁ := by
    have hfst : Q₁.map Prod.fst = P_α.prod P_y := fst_jointParamCondQoI P_α P_y P_z
    exact (hfst ▸ hS_meas).comp_ae_measurable' measurable_fst.aemeasurable
  have hae := classicalOptimalOp_comp_fst_ae_eq_condExp P_α P_y P_z (hz.integrable one_le_two)
  have h_eq :
      ∫ p, ‖p.2 - classicalOptimalOp P_z p.1‖ ^ 2 ∂Q₁ =
        ∫ p, ‖p.2 - Q₁[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] p‖ ^ 2 ∂Q₁ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with p hp
    rw [hp]
  rw [h_eq]
  exact condExp_mse_le measurable_fst.comap_le hz hS hS_comap

/-- Uniqueness of the optimal classical operator learning predictor on
`jointParamCondQoI P_α P_y P_z`. -/
theorem classicalPopulationMSE_eq_iff_ae_eq
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsMarkovKernel P_z]
    (hz : MemLp Prod.snd 2 (jointParamCondQoI P_α P_y P_z))
    (S : A × Y → Z) (hS_meas : AEStronglyMeasurable S (P_α.prod P_y))
    (hS : MemLp (fun p ↦ S p.1) 2 (jointParamCondQoI P_α P_y P_z)) :
    ∫ p, ‖p.2 - S p.1‖ ^ 2 ∂(jointParamCondQoI P_α P_y P_z) =
      ∫ p, ‖p.2 - classicalOptimalOp P_z p.1‖ ^ 2 ∂(jointParamCondQoI P_α P_y P_z) ↔
      S =ᵐ[P_α.prod P_y] classicalOptimalOp P_z := by
  let Q₁ := jointParamCondQoI P_α P_y P_z
  have hfst : Q₁.map Prod.fst = P_α.prod P_y := fst_jointParamCondQoI P_α P_y P_z
  have hS_comap : AEStronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
      (fun p : (A × Y) × Z ↦ S p.1) Q₁ :=
    (hfst ▸ hS_meas).comp_ae_measurable' measurable_fst.aemeasurable
  have hae := classicalOptimalOp_comp_fst_ae_eq_condExp P_α P_y P_z (hz.integrable one_le_two)
  have hstar_Lp : MemLp (fun p : (A × Y) × Z ↦ classicalOptimalOp P_z p.1) 2 Q₁ :=
    (memLp_two_condExp measurable_fst.comap_le hz).ae_eq hae.symm
  have hdiff_Lp :
      Integrable (fun p : (A × Y) × Z ↦ ‖classicalOptimalOp P_z p.1 - S p.1‖ ^ 2) Q₁ :=
    (hstar_Lp.sub hS).integrable_norm_pow two_ne_zero
  have hdiff_meas : AEStronglyMeasurable
      (fun w ↦ ‖classicalOptimalOp P_z w - S w‖ ^ 2) (P_α.prod P_y) :=
    (((stronglyMeasurable_classicalOptimalOp P_z).aestronglyMeasurable.sub
      hS_meas).norm.pow 2)
  have hdiff_int :
      Integrable (fun w ↦ ‖classicalOptimalOp P_z w - S w‖ ^ 2) (P_α.prod P_y) := by
    rw [← hfst] at hdiff_meas ⊢
    exact (integrable_map_measure hdiff_meas measurable_fst.aemeasurable).mpr hdiff_Lp
  have h_eq :
      ∫ p, ‖p.2 - classicalOptimalOp P_z p.1‖ ^ 2 ∂Q₁ =
        ∫ p, ‖p.2 - Q₁[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] p‖ ^ 2 ∂Q₁ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with p hp
    rw [hp]
  have h_diff_eq :
      ∫ p, ‖Q₁[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance] p - S p.1‖ ^ 2 ∂Q₁ =
        ∫ w, ‖classicalOptimalOp P_z w - S w‖ ^ 2 ∂(P_α.prod P_y) := by
    rw [← hfst, integral_map measurable_fst.aemeasurable (hfst ▸ hdiff_meas)]
    refine integral_congr_ae ?_
    filter_upwards [hae] with p hp
    rw [hp]
  rw [h_eq, condExp_mse_pythagorean measurable_fst.comap_le hz hS hS_comap, h_diff_eq,
    add_eq_left,
    integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hdiff_int]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with w hw
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hw))).symm
  · filter_upwards [h] with w hw
    simp [hw]

end FactoredICONOptimality

/-! ### Subsection 3.3: Implicit Bayesian Inference and Posterior Predictive Equivalence -/

section ImplicitBayesianInference

variable {A Y Z : Type*} [MeasurableSpace A] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Joint distribution $\mathbb{P}_{\alpha, \{(y^j, z^j)\}_{j=1}^{J-1}}$ of the operator parameter
$\alpha \in A$ and $N = J - 1$ context demonstration pairs. -/
noncomputable def paramDemosJointMeasure (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) : Measure (A × (Fin N → Y × Z)) :=
  P_α ⊗ₘ demosGivenParamKernel P_y P_z N

theorem paramDemosJointMeasure_def (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) :
    paramDemosJointMeasure P_α P_y P_z N = P_α ⊗ₘ demosGivenParamKernel P_y P_z N := rfl

instance isFiniteMeasure_paramDemosJointMeasure (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) [IsFiniteMeasure P_α] [IsFiniteMeasure P_y]
    [IsFiniteKernel P_z] : IsFiniteMeasure (paramDemosJointMeasure P_α P_y P_z N) := by
  rw [paramDemosJointMeasure]; infer_instance

instance isProbabilityMeasure_paramDemosJointMeasure (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) [IsProbabilityMeasure P_α] [IsProbabilityMeasure P_y]
    [IsMarkovKernel P_z] : IsProbabilityMeasure (paramDemosJointMeasure P_α P_y P_z N) := by
  rw [paramDemosJointMeasure]; infer_instance

@[simp]
theorem snd_paramDemosJointMeasure (P_α : Measure A) (P_y : Measure Y)
    (P_z : Kernel (A × Y) Z) (N : ℕ) [SFinite P_α] :
    (paramDemosJointMeasure P_α P_y P_z N).snd = demosGivenParamKernel P_y P_z N ∘ₘ P_α := by
  rw [paramDemosJointMeasure, Measure.snd_compProd]

/-- Bayesian posterior distribution kernel
$\mathbb{P}_{\alpha \mid \{(y^j, z^j)\}_{j=1}^{J-1}} :
\mathrm{Kernel}\;(\mathrm{Fin}\;N \to Y \times Z)\;A$ of $\alpha \in A$ given $N = J - 1$ context
demonstration pairs. -/
noncomputable def paramPosteriorKernel [StandardBorelSpace A] [Nonempty A]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsFiniteKernel P_z] :
    Kernel (Fin N → Y × Z) A :=
  ((paramDemosJointMeasure P_α P_y P_z N).map Prod.swap).condKernel

theorem paramPosteriorKernel_def [StandardBorelSpace A] [Nonempty A]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsFiniteKernel P_z] :
    paramPosteriorKernel P_α P_y P_z N =
      ((paramDemosJointMeasure P_α P_y P_z N).map Prod.swap).condKernel := rfl

/-- `paramPosteriorKernel` coincides with `ProbabilityTheory.posterior` applied to
`demosGivenParamKernel P_y P_z N` and prior `P_α`. -/
theorem paramPosteriorKernel_eq_posterior [StandardBorelSpace A] [Nonempty A]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsFiniteKernel P_z] :
    paramPosteriorKernel P_α P_y P_z N = (demosGivenParamKernel P_y P_z N)†P_α := rfl

instance isMarkovKernel_paramPosteriorKernel [StandardBorelSpace A] [Nonempty A]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsFiniteKernel P_z] :
    IsMarkovKernel (paramPosteriorKernel P_α P_y P_z N) := by
  rw [paramPosteriorKernel]; infer_instance

/-- Disintegration property of `paramPosteriorKernel`. -/
theorem compProd_paramPosteriorKernel_eq_map_swap [StandardBorelSpace A] [Nonempty A]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsFiniteKernel P_z] :
    (demosGivenParamKernel P_y P_z N ∘ₘ P_α) ⊗ₘ paramPosteriorKernel P_α P_y P_z N =
      (paramDemosJointMeasure P_α P_y P_z N).map Prod.swap :=
  compProd_posterior_eq_map_swap

/-- Bayesian posterior predictive operator mapping a parameter posterior kernel
$\mathrm{post} : \mathrm{Kernel}\;(\mathrm{Fin}\;N \to Y \times Z)\;A$ and likelihood kernel
$\mathbb{P}_{z \mid y, \alpha} : \mathrm{Kernel}\;(A \times Y)\;Z$ to the predictive kernel on
$Y \times (\mathrm{Fin}\;N \to Y \times Z) \to Z$. -/
noncomputable def bayesPredictiveOfPosterior {N : ℕ}
    (post : Kernel (Fin N → Y × Z) A) (P_z : Kernel (A × Y) Z) :
    Kernel (Y × (Fin N → Y × Z)) Z :=
  P_z ∘ₖ ((post.prodMkLeft Y) ×ₖ (Kernel.deterministic Prod.fst measurable_fst))

theorem bayesPredictiveOfPosterior_def {N : ℕ}
    (post : Kernel (Fin N → Y × Z) A) (P_z : Kernel (A × Y) Z) :
    bayesPredictiveOfPosterior post P_z =
      P_z ∘ₖ ((post.prodMkLeft Y) ×ₖ (Kernel.deterministic Prod.fst measurable_fst)) := rfl

instance isSFiniteKernel_bayesPredictiveOfPosterior {N : ℕ}
    (post : Kernel (Fin N → Y × Z) A) (P_z : Kernel (A × Y) Z)
    [IsSFiniteKernel P_z] :
    IsSFiniteKernel (bayesPredictiveOfPosterior post P_z) := by
  rw [bayesPredictiveOfPosterior]; infer_instance

instance isFiniteKernel_bayesPredictiveOfPosterior {N : ℕ}
    (post : Kernel (Fin N → Y × Z) A) (P_z : Kernel (A × Y) Z)
    [IsFiniteKernel post] [IsFiniteKernel P_z] :
    IsFiniteKernel (bayesPredictiveOfPosterior post P_z) := by
  rw [bayesPredictiveOfPosterior]; infer_instance

instance isMarkovKernel_bayesPredictiveOfPosterior {N : ℕ}
    (post : Kernel (Fin N → Y × Z) A) (P_z : Kernel (A × Y) Z)
    [IsMarkovKernel post] [IsMarkovKernel P_z] :
    IsMarkovKernel (bayesPredictiveOfPosterior post P_z) := by
  rw [bayesPredictiveOfPosterior]; infer_instance

/-- Setwise evaluation of `bayesPredictiveOfPosterior post P_z` at a prompt $w = (y^J, c)$ and
measurable set $B \subseteq Z$. -/
@[simp]
theorem bayesPredictiveOfPosterior_apply' {N : ℕ}
    (post : Kernel (Fin N → Y × Z) A) [IsSFiniteKernel post]
    (P_z : Kernel (A × Y) Z) (w : Y × (Fin N → Y × Z))
    {B : Set Z} (hB : MeasurableSet B) :
    bayesPredictiveOfPosterior post P_z w B =
      ∫⁻ α, P_z (α, w.1) B ∂(post w.2) := by
  rw [bayesPredictiveOfPosterior, Kernel.comp_apply' _ _ _ hB,
    Kernel.lintegral_prod_deterministic measurable_fst (post.prodMkLeft Y) w
      (Kernel.measurable_coe P_z hB),
    Kernel.prodMkLeft_apply]

/-- Measure-level evaluation of `bayesPredictiveOfPosterior post P_z` at a prompt $w = (y^J, c)$
as the composition of $\alpha \mapsto P_z(\alpha, y^J)$ with $\mathrm{post}\;c$. -/
theorem bayesPredictiveOfPosterior_apply {N : ℕ}
    (post : Kernel (Fin N → Y × Z) A) [IsSFiniteKernel post]
    (P_z : Kernel (A × Y) Z) (w : Y × (Fin N → Y × Z)) :
    bayesPredictiveOfPosterior post P_z w =
      (P_z.comap (fun α : A ↦ (α, w.1)) measurable_prodMk_right) ∘ₘ (post w.2) := by
  ext B hB
  rw [bayesPredictiveOfPosterior_apply' post P_z w hB,
    Measure.bind_apply hB (Kernel.aemeasurable _)]
  rfl

/-- Bochner integral against `bayesPredictiveOfPosterior post P_z w`. -/
theorem integral_bayesPredictiveOfPosterior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    (post : Kernel (Fin N → Y × Z) A) [IsSFiniteKernel post]
    (P_z : Kernel (A × Y) Z) (w : Y × (Fin N → Y × Z))
    {f : Z → E} (hf : Integrable f (bayesPredictiveOfPosterior post P_z w)) :
    ∫ z, f z ∂(bayesPredictiveOfPosterior post P_z w) =
      ∫ α, (∫ z, f z ∂P_z (α, w.1)) ∂(post w.2) := by
  rw [bayesPredictiveOfPosterior_apply, Measure.comp_eq_comp_const_apply] at hf ⊢
  rw [ProbabilityTheory.Kernel.integral_comp hf]
  rfl

/-- Bayesian posterior predictive distribution kernel
$\mathbb{Q}^{\mathrm{Bayes}}_{z^J \mid y^J, \{(y^j, z^j)\}_{j=1}^{J-1}}$ obtained by integrating
the likelihood against `paramPosteriorKernel P_α P_y P_z N`. -/
noncomputable def posteriorPredictiveKernel [StandardBorelSpace A] [Nonempty A]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsFiniteKernel P_z] :
    Kernel (Y × (Fin N → Y × Z)) Z :=
  bayesPredictiveOfPosterior (paramPosteriorKernel P_α P_y P_z N) P_z

theorem posteriorPredictiveKernel_def [StandardBorelSpace A] [Nonempty A]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsFiniteKernel P_z] :
    posteriorPredictiveKernel P_α P_y P_z N =
      bayesPredictiveOfPosterior (paramPosteriorKernel P_α P_y P_z N) P_z := rfl

instance isMarkovKernel_posteriorPredictiveKernel [StandardBorelSpace A] [Nonempty A]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsMarkovKernel P_z] :
    IsMarkovKernel (posteriorPredictiveKernel P_α P_y P_z N) := by
  rw [posteriorPredictiveKernel]; infer_instance

/-- Setwise evaluation of `posteriorPredictiveKernel` at a prompt $w = (y^J, c)$ and measurable
set $B \subseteq Z$. -/
@[simp]
theorem posteriorPredictiveKernel_apply' [StandardBorelSpace A] [Nonempty A]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsFiniteKernel P_z]
    (w : Y × (Fin N → Y × Z)) {B : Set Z} (hB : MeasurableSet B) :
    posteriorPredictiveKernel P_α P_y P_z N w B =
      ∫⁻ α, P_z (α, w.1) B ∂(paramPosteriorKernel P_α P_y P_z N w.2) :=
  bayesPredictiveOfPosterior_apply' (paramPosteriorKernel P_α P_y P_z N) P_z w hB

private lemma lintegral_paramPosteriorKernel_eq [StandardBorelSpace A] [Nonempty A]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsFiniteKernel P_z]
    {f : A × (Fin N → Y × Z) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ c, ∫⁻ α, f (α, c) ∂(paramPosteriorKernel P_α P_y P_z N c)
      ∂(demosGivenParamKernel P_y P_z N ∘ₘ P_α) =
    ∫⁻ α, ∫⁻ c, f (α, c) ∂(demosGivenParamKernel P_y P_z N α) ∂P_α := by
  have h1 :
      ∫⁻ c, ∫⁻ α, f (α, c) ∂(paramPosteriorKernel P_α P_y P_z N c)
        ∂(demosGivenParamKernel P_y P_z N ∘ₘ P_α) =
      ∫⁻ p, (f ∘ Prod.swap) p
        ∂((demosGivenParamKernel P_y P_z N ∘ₘ P_α) ⊗ₘ paramPosteriorKernel P_α P_y P_z N) :=
    (Measure.lintegral_compProd (hf.comp measurable_swap)).symm
  rw [h1, compProd_paramPosteriorKernel_eq_map_swap,
    lintegral_map (hf.comp measurable_swap) measurable_swap]
  simp only [Function.comp_apply, Prod.swap_swap, paramDemosJointMeasure]
  exact Measure.lintegral_compProd hf

/-- **Fundamental Bayesian Disintegration of the ICON Joint Distribution**:
composing `iconPromptMeasure P_α P_y P_z N` with `posteriorPredictiveKernel P_α P_y P_z N`
recovers `iconJointMeasure P_α P_y P_z N`. -/
theorem iconJointMeasure_eq_compProd_posteriorPredictiveKernel
    [StandardBorelSpace A] [Nonempty A]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsMarkovKernel P_z] :
    iconPromptMeasure P_α P_y P_z N ⊗ₘ posteriorPredictiveKernel P_α P_y P_z N =
      iconJointMeasure P_α P_y P_z N := by
  let post := paramPosteriorKernel P_α P_y P_z N
  let P_z_pull : Kernel (A × (Y × (Fin N → Y × Z))) Z :=
    P_z.comap (fun p : A × (Y × (Fin N → Y × Z)) ↦ (p.1, p.2.1))
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  ext s hs
  rw [Measure.compProd_apply hs, iconPromptMeasure_eq_prod]
  have h_eval : ∀ w : Y × (Fin N → Y × Z),
      posteriorPredictiveKernel P_α P_y P_z N w (Prod.mk w ⁻¹' s) =
        ∫⁻ α, P_z_pull (α, w) (Prod.mk w ⁻¹' s) ∂(post w.2) := fun w ↦ by
    rw [posteriorPredictiveKernel_apply' P_α P_y P_z N w (measurable_prodMk_left hs)]
    rfl
  simp_rw [h_eval]
  have h_meas_inner :
      Measurable (fun p : A × (Y × (Fin N → Y × Z)) ↦ P_z_pull p (Prod.mk p.2 ⁻¹' s)) := by
    have ht : MeasurableSet
        ((fun q : (A × (Y × (Fin N → Y × Z))) × Z ↦ (q.1.2, q.2)) ⁻¹' s) :=
      hs.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact Kernel.measurable_kernel_prodMk_left ht
  have h_meas_post :
      Measurable (fun w : Y × (Fin N → Y × Z) ↦
        ∫⁻ α, P_z_pull (α, w) (Prod.mk w ⁻¹' s) ∂(post w.2)) := by
    have h_comp :
        (fun w : Y × (Fin N → Y × Z) ↦ ∫⁻ α, P_z_pull (α, w) (Prod.mk w ⁻¹' s) ∂(post w.2)) =
        (fun w : Y × (Fin N → Y × Z) ↦
          ∫⁻ α, (fun q : (Y × (Fin N → Y × Z)) × A ↦
            P_z_pull (q.2, q.1) (Prod.mk q.1 ⁻¹' s)) (w, α) ∂((post.prodMkLeft Y) w)) := rfl
    rw [h_comp]
    exact Measurable.lintegral_kernel_prod_right (h_meas_inner.comp measurable_swap)
  rw [MeasureTheory.lintegral_prod_symm _ h_meas_post.aemeasurable]
  have h_swap_y_α : ∀ c : Fin N → Y × Z,
      ∫⁻ yJ, ∫⁻ α, P_z_pull (α, (yJ, c)) (Prod.mk (yJ, c) ⁻¹' s) ∂(post c) ∂P_y =
      ∫⁻ α, ∫⁻ yJ, P_z_pull (α, (yJ, c)) (Prod.mk (yJ, c) ⁻¹' s) ∂P_y ∂(post c) := fun c ↦
    lintegral_lintegral_swap
      (h_meas_inner.comp (measurable_snd.prodMk
        (measurable_fst.prodMk measurable_const))).aemeasurable
  simp_rw [h_swap_y_α]
  have h_meas_f :
      Measurable (fun p : A × (Fin N → Y × Z) ↦
        ∫⁻ yJ, P_z_pull (p.1, (yJ, p.2)) (Prod.mk (yJ, p.2) ⁻¹' s) ∂P_y) := by
    have h_eq_f :
        (fun p : A × (Fin N → Y × Z) ↦
          ∫⁻ yJ, P_z_pull (p.1, (yJ, p.2)) (Prod.mk (yJ, p.2) ⁻¹' s) ∂P_y) =
        (fun p : A × (Fin N → Y × Z) ↦
          ∫⁻ yJ, (fun q : (A × (Fin N → Y × Z)) × Y ↦
            P_z_pull (q.1.1, (q.2, q.1.2)) (Prod.mk (q.2, q.1.2) ⁻¹' s)) (p, yJ)
            ∂(Kernel.const (A × (Fin N → Y × Z)) P_y p)) := rfl
    rw [h_eq_f]
    exact Measurable.lintegral_kernel_prod_right
      (h_meas_inner.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
  rw [lintegral_paramPosteriorKernel_eq P_α P_y P_z N h_meas_f]
  rw [iconJointMeasure_eq_comp, Measure.bind_apply hs (Kernel.aemeasurable _)]
  refine lintegral_congr fun α ↦ ?_
  rw [promptQueryGivenParamKernel, Kernel.compProd_apply hs, promptGivenParamKernel_apply,
    MeasureTheory.lintegral_prod_symm]
  exact (h_meas_inner.comp (measurable_const.prodMk measurable_id)).aemeasurable

/-- **Bayesian Equivalence of the ICON Conditional Distribution**:
for `iconPromptMeasure P_α P_y P_z N`-almost every prompt, `posteriorPredictiveKernel P_α P_y P_z N`
coincides with `iconCondKernel P_α P_y P_z N`. -/
theorem posteriorPredictiveKernel_ae_eq_iconCondKernel
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Z] [Nonempty Z]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsMarkovKernel P_z] :
    posteriorPredictiveKernel P_α P_y P_z N =ᵐ[iconPromptMeasure P_α P_y P_z N]
      iconCondKernel P_α P_y P_z N :=
  eq_condKernel_of_measure_eq_compProd (posteriorPredictiveKernel P_α P_y P_z N)
    (iconJointMeasure_eq_compProd_posteriorPredictiveKernel P_α P_y P_z N).symm

/-- **ICON Implicitly Approximates the Mean of the Bayesian Posterior Predictive Distribution**:
for `iconPromptMeasure P_α P_y P_z N`-almost every prompt, the optimal ICON operator
`iconRegressionOp (iconCondKernel P_α P_y P_z N)` equals the mean
`iconRegressionOp (posteriorPredictiveKernel P_α P_y P_z N)` of the Bayesian posterior predictive
distribution. -/
theorem iconRegressionOp_iconCondKernel_ae_eq_posteriorPredictive
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [StandardBorelSpace Z] [Nonempty Z]
    [StandardBorelSpace A] [Nonempty A]
    (P_α : Measure A) (P_y : Measure Y) (P_z : Kernel (A × Y) Z) (N : ℕ)
    [IsFiniteMeasure P_α] [IsFiniteMeasure P_y] [IsMarkovKernel P_z] :
    iconRegressionOp (iconCondKernel P_α P_y P_z N) =ᵐ[iconPromptMeasure P_α P_y P_z N]
      iconRegressionOp (posteriorPredictiveKernel P_α P_y P_z N) := by
  filter_upwards [(posteriorPredictiveKernel_ae_eq_iconCondKernel P_α P_y P_z N).symm] with w hw
  simp only [iconRegressionOp, hw]

end ImplicitBayesianInference

/-! ### Latent Variable Re-parametrization Invariance and Non-i.i.d. Witness -/

section LatentReparametrizationAndNonVacuity

variable {A A' Y Z : Type*} [MeasurableSpace A] [MeasurableSpace A']
  [MeasurableSpace Y] [MeasurableSpace Z]

/-- If $P_z$ factors through a measurable latent variable map $g : A \to A'$ via
$P_z(\alpha, y) = P_z'(g(\alpha), y)$, then `pairGivenParamKernel P_y P_z` is the pullback of
`pairGivenParamKernel P_y P_z'` along $g$. -/
theorem pairGivenParamKernel_comap_of_factor
    (P_y : Measure Y) [SFinite P_y]
    (P_z : Kernel (A × Y) Z) (P_z' : Kernel (A' × Y) Z) [IsSFiniteKernel P_z']
    {g : A → A'} (hg : Measurable g)
    (hfactor : P_z = P_z'.comap (Prod.map g id) (hg.prodMap measurable_id)) :
    pairGivenParamKernel P_y P_z = (pairGivenParamKernel P_y P_z').comap g hg := by
  have : IsSFiniteKernel P_z := by rw [hfactor]; infer_instance
  ext α s hs
  rw [Kernel.comap_apply', pairGivenParamKernel_apply' P_y P_z α hs,
    pairGivenParamKernel_apply' P_y P_z' (g α) hs, hfactor]
  rfl

/-- If $P_z$ factors through a measurable latent map $g : A \to A'$, then
`demosGivenParamKernel P_y P_z N` is the pullback of `demosGivenParamKernel P_y P_z' N`
along $g$. -/
theorem demosGivenParamKernel_comap_of_factor
    (P_y : Measure Y) [IsFiniteMeasure P_y]
    (P_z : Kernel (A × Y) Z) (P_z' : Kernel (A' × Y) Z) [IsFiniteKernel P_z']
    {g : A → A'} (hg : Measurable g)
    (hfactor : P_z = P_z'.comap (Prod.map g id) (hg.prodMap measurable_id)) (N : ℕ) :
    demosGivenParamKernel P_y P_z N = (demosGivenParamKernel P_y P_z' N).comap g hg := by
  have : IsFiniteKernel P_z := by rw [hfactor]; infer_instance
  have hpair := pairGivenParamKernel_comap_of_factor P_y P_z P_z' hg hfactor
  ext1 α
  rw [Kernel.comap_apply, demosGivenParamKernel_apply, demosGivenParamKernel_apply, hpair]
  rfl

/-- If $P_z$ factors through a measurable latent map $g : A \to A'$, then
`promptQueryGivenParamKernel P_y P_z N` is the pullback of `promptQueryGivenParamKernel P_y P_z' N`
along $g$. -/
theorem promptQueryGivenParamKernel_comap_of_factor
    (P_y : Measure Y) [IsFiniteMeasure P_y]
    (P_z : Kernel (A × Y) Z) (P_z' : Kernel (A' × Y) Z) [IsFiniteKernel P_z']
    {g : A → A'} (hg : Measurable g)
    (hfactor : P_z = P_z'.comap (Prod.map g id) (hg.prodMap measurable_id)) (N : ℕ) :
    promptQueryGivenParamKernel P_y P_z N =
      (promptQueryGivenParamKernel P_y P_z' N).comap g hg := by
  have : IsFiniteKernel P_z := by rw [hfactor]; infer_instance
  have hdemos := demosGivenParamKernel_comap_of_factor P_y P_z P_z' hg hfactor N
  have hprompt :
      promptGivenParamKernel P_y P_z N = (promptGivenParamKernel P_y P_z' N).comap g hg := by
    ext1 α
    rw [Kernel.comap_apply, promptGivenParamKernel_apply, promptGivenParamKernel_apply, hdemos]
    rfl
  ext α s hs
  rw [Kernel.comap_apply', promptQueryGivenParamKernel, promptQueryGivenParamKernel,
    Kernel.compProd_apply hs, Kernel.compProd_apply hs, hprompt, Kernel.comap_apply, hfactor]
  rfl

/-- **Latent Variable Re-parametrization Invariance of the ICON Joint Distribution**:
if $\zeta = g(\alpha)$ is a measurable latent representation ($g : A \to A'$) such that
$P_z(\alpha, y) = P_z'(g(\alpha), y)$, then replacing the prior $P_\alpha$ by its latent
pushforward $P_\zeta = P_\alpha.\mathrm{map}\;g$ and the likelihood by $P_z'$ leaves
`iconJointMeasure` invariant. -/
theorem iconJointMeasure_map_of_factor
    (P_α : Measure A) [SFinite P_α] (P_y : Measure Y) [IsFiniteMeasure P_y]
    (P_z : Kernel (A × Y) Z) (P_z' : Kernel (A' × Y) Z) [IsFiniteKernel P_z']
    {g : A → A'} (hg : Measurable g)
    (hfactor : P_z = P_z'.comap (Prod.map g id) (hg.prodMap measurable_id)) (N : ℕ) :
    iconJointMeasure (P_α.map g) P_y P_z' N = iconJointMeasure P_α P_y P_z N := by
  have : IsFiniteKernel P_z := by rw [hfactor]; infer_instance
  have h_comap := promptQueryGivenParamKernel_comap_of_factor P_y P_z P_z' hg hfactor N
  rw [iconJointMeasure, iconParamJointMeasure,
    ← Measure.map_prodMap_compProd_comap P_α (promptQueryGivenParamKernel P_y P_z' N) hg,
    ← h_comap, Measure.snd, Measure.map_map measurable_snd (hg.prodMap measurable_id)]
  rfl

/-- Latent variable re-parametrization invariance of `iconPromptMeasure`. -/
theorem iconPromptMeasure_map_of_factor
    (P_α : Measure A) [SFinite P_α] (P_y : Measure Y) [IsFiniteMeasure P_y]
    (P_z : Kernel (A × Y) Z) (P_z' : Kernel (A' × Y) Z) [IsFiniteKernel P_z']
    {g : A → A'} (hg : Measurable g)
    (hfactor : P_z = P_z'.comap (Prod.map g id) (hg.prodMap measurable_id)) (N : ℕ) :
    iconPromptMeasure (P_α.map g) P_y P_z' N = iconPromptMeasure P_α P_y P_z N := by
  rw [iconPromptMeasure, iconPromptMeasure,
    iconJointMeasure_map_of_factor P_α P_y P_z P_z' hg hfactor N]

/-- Latent variable re-parametrization invariance of `iconCondKernel`. -/
theorem iconCondKernel_map_of_factor [StandardBorelSpace Z] [Nonempty Z]
    (P_α : Measure A) [IsFiniteMeasure P_α] (P_y : Measure Y) [IsFiniteMeasure P_y]
    (P_z : Kernel (A × Y) Z) (P_z' : Kernel (A' × Y) Z) [IsFiniteKernel P_z']
    {g : A → A'} (hg : Measurable g)
    (hfactor : P_z = P_z'.comap (Prod.map g id) (hg.prodMap measurable_id)) (N : ℕ) :
    iconCondKernel (P_α.map g) P_y P_z' N =
      have : IsFiniteKernel P_z := by rw [hfactor]; infer_instance
      iconCondKernel P_α P_y P_z N := by
  have : IsFiniteKernel P_z := by rw [hfactor]; infer_instance
  simp only [iconCondKernel, iconJointMeasure_map_of_factor P_α P_y P_z P_z' hg hfactor N]

/-- **Latent Variable Invariance of the Bayesian Posterior Predictive Distribution**:
for any measurable latent representation $\zeta = g(\alpha) \in A'$ through which the likelihood
factors as $P_z(\alpha, y) = P_z'(g(\alpha), y)$, the Bayesian posterior predictive kernel computed
in the latent space $A'$ with latent prior $P_\zeta = P_\alpha.\mathrm{map}\;g$ agrees
`iconPromptMeasure`-almost everywhere with `iconCondKernel P_α P_y P_z N`. -/
theorem posteriorPredictiveKernel_map_ae_eq_iconCondKernel_of_factor
    [StandardBorelSpace A'] [Nonempty A'] [StandardBorelSpace Z] [Nonempty Z]
    (P_α : Measure A) [IsFiniteMeasure P_α] (P_y : Measure Y) [IsFiniteMeasure P_y]
    (P_z : Kernel (A × Y) Z) (P_z' : Kernel (A' × Y) Z) [IsMarkovKernel P_z']
    {g : A → A'} (hg : Measurable g)
    (hfactor : P_z = P_z'.comap (Prod.map g id) (hg.prodMap measurable_id)) (N : ℕ) :
    posteriorPredictiveKernel (P_α.map g) P_y P_z' N =ᵐ[iconPromptMeasure P_α P_y P_z N]
      have : IsMarkovKernel P_z := by rw [hfactor]; infer_instance
      iconCondKernel P_α P_y P_z N := by
  have : IsMarkovKernel P_z := by rw [hfactor]; infer_instance
  rw [← iconPromptMeasure_map_of_factor P_α P_y P_z P_z' hg hfactor N]
  simp only [iconCondKernel, ← iconJointMeasure_map_of_factor P_α P_y P_z P_z' hg hfactor N]
  exact posteriorPredictiveKernel_ae_eq_iconCondKernel (P_α.map g) P_y P_z' N

/-- **Non-i.i.d. Coupling Witness**:
there exist probability measures $P_\alpha$ on $A = \mathrm{Bool}$ and $P_y$ on $Y = \mathrm{Unit}$
and a Markov likelihood kernel
$P_z : \mathrm{Kernel}\;(\mathrm{Bool} \times \mathrm{Unit})\;\mathrm{Bool}$ such that for $N = 1$
context demonstration pair ($J = 2$ pairs total), the ICON joint distribution
`iconJointMeasure P_α P_y P_z 1` is strictly distinct from the independent product of marginals
`marginalCondQoI P_α P_y P_z`. -/
theorem exists_iconJointMeasure_ne_independent_marginal :
    ∃ (P_α : Measure Bool) (P_y : Measure Unit) (P_z : Kernel (Bool × Unit) Bool),
      IsProbabilityMeasure P_α ∧ IsProbabilityMeasure P_y ∧ IsMarkovKernel P_z ∧
      (iconJointMeasure P_α P_y P_z 1).map (fun p ↦ (p.1.2 0, (p.1.1, p.2))) ≠
        (marginalCondQoI P_α P_y P_z).prod (marginalCondQoI P_α P_y P_z) := by
  let P_α : Measure Bool :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false
  let P_y : Measure Unit := Measure.dirac ()
  let P_z : Kernel (Bool × Unit) Bool := Kernel.deterministic Prod.fst measurable_fst
  have hP_α_prob : IsProbabilityMeasure P_α := by
    refine ⟨?_⟩
    simp only [P_α, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two
  have hP_y_prob : IsProbabilityMeasure P_y := inferInstance
  have hP_z_markov : IsMarkovKernel P_z := inferInstance
  refine ⟨P_α, P_y, P_z, hP_α_prob, hP_y_prob, hP_z_markov, ?_⟩
  intro h_eq
  let E : Set ((Unit × Bool) × (Unit × Bool)) := {(((), true), ((), false))}
  have hE_meas : MeasurableSet E := measurableSet_singleton _
  have h_pair : ∀ b : Bool, pairGivenParamKernel P_y P_z b = Measure.dirac ((), b) := fun b ↦ by
    ext s hs
    rw [pairGivenParamKernel_apply' P_y P_z b hs, lintegral_dirac' _ (by fun_prop),
      Kernel.deterministic_apply, Measure.dirac_apply' _ (measurable_prodMk_left hs),
      Measure.dirac_apply' _ hs]
    rfl
  have h_marg : marginalCondQoI P_α P_y P_z =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac ((), true) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac ((), false) := by
    rw [← pairGivenParamKernel_comp_prior, Measure.comp_add, Measure.comp_smul, Measure.comp_smul,
      Measure.dirac_bind (Kernel.measurable _), Measure.dirac_bind (Kernel.measurable _),
      h_pair true, h_pair false]
  have h_rhs : ((marginalCondQoI P_α P_y P_z).prod (marginalCondQoI P_α P_y P_z)) E ≠ 0 := by
    have hE_prod : E = {((), true)} ×ˢ {((), false)} := by ext x; simp [E]
    rw [hE_prod, Measure.prod_prod, h_marg]
    simp
  have h_lhs :
      ((iconJointMeasure P_α P_y P_z 1).map (fun p ↦ (p.1.2 0, (p.1.1, p.2)))) E = 0 := by
    let f : (Unit × (Fin 1 → Unit × Bool)) × Bool → (Unit × Bool) × (Unit × Bool) :=
      fun p ↦ (p.1.2 0, (p.1.1, p.2))
    have hf : Measurable f := by fun_prop
    rw [Measure.map_apply hf hE_meas, iconJointMeasure_eq_comp,
      Measure.comp_add, Measure.comp_smul, Measure.comp_smul,
      Measure.dirac_bind (Kernel.measurable _), Measure.dirac_bind (Kernel.measurable _)]
    have h_demos : ∀ b : Bool,
        demosGivenParamKernel P_y P_z 1 b = Measure.dirac (fun _ : Fin 1 ↦ ((), b)) := fun b ↦ by
      rw [demosGivenParamKernel_succ, demosGivenParamKernel_zero,
        Kernel.map_apply _ (MeasurableEquiv.measurable _), Kernel.prod_apply, h_pair b,
        Kernel.const_apply, Measure.dirac_prod_dirac,
        Measure.map_dirac' (MeasurableEquiv.measurable _)]
      congr 1
      ext i
      rcases Fin.eq_zero i with rfl
      rfl
    have h_zero : ∀ b : Bool, promptQueryGivenParamKernel P_y P_z 1 b (f ⁻¹' E) = 0 := fun b ↦ by
      rw [promptQueryGivenParamKernel, Kernel.compProd_apply (hf hE_meas),
        promptGivenParamKernel_apply, h_demos b, Measure.dirac_prod_dirac,
        lintegral_dirac' _ (by fun_prop), Kernel.comap_apply', Kernel.deterministic_apply,
        Measure.dirac_apply' _ (measurable_prodMk_left (hf hE_meas))]
      cases b <;> simp [f, E]
    simp [h_zero]
  exact h_rhs (h_eq ▸ h_lhs)

end LatentReparametrizationAndNonVacuity

end Papers.arxiv_2509_05186
