module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alisson Tezzin, Bárbara Amaral, Jonte R.
   Hance, "Sufficiency of the counterfactual account of Lüders' rule to rule out ontological
   models of quantum mechanics", arXiv:2502.15615 (v3), https://arxiv.org/abs/2502.15615v3, DOI:
   https://doi.org/10.1103/65zd-1lys. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15615.Compatibility
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Deterministic
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.ConditionalProbability

/-!
# State-Updating and Deterministic Ontological Models

Formalization of Section 5 (`sec:omf`), Section 6.1 (`sec:analyzingModels`), Section 7.2
(`sec:contrastingPictures`), and Appendix B (Proofs of Lemma 2, Corollary 1, and Lemma 4) of
Tezzin, Amaral, and Hance (*Phys. Rev. A* 112, 052208, `arXiv:2502.15615v3`).

## Main declarations

- `Papers.arxiv_2502_15615.kernelCondMeasure`: kernel-weighted Bayesian state-update rule
  $\tau_{[\hat{A} \in \Delta]}(\mu)(\Omega) = \int_\Omega
  \frac{\kappa_\lambda[\hat{A}\in\Delta]}{\int_\Lambda \kappa_{\lambda'}[\hat{A}\in\Delta]\,
  \mu(d\lambda')}\,\mu(d\lambda)$.
- `Papers.arxiv_2502_15615.StateUpdatingOntologicalModel`: Definition 1 (`def:ontologicalModel`),
  state-updating ontological model for a scenario $\mathcal{O}_S \subseteq \mathcal{O}$ on a
  measurable ontic space $\boldsymbol{\Lambda}$.
- `Papers.arxiv_2502_15615.StateUpdatingOntologicalModel.IsDeterministic`,
  `Papers.arxiv_2502_15615.DeterministicOntologicalModel`: Definition 2
  (`def:detOntologicalModel`) and equivalence between deterministic Markov kernels and random
  variables (`toStateUpdatingModel`, `ofIsDeterministic`,
  `exists_stateUpdating_deterministic_iff_exists_deterministic`).
- `Papers.arxiv_2502_15615.StateUpdatingOntologicalModel.expectation_funcCalc_eq`,
  `Papers.arxiv_2502_15615.StateUpdatingOntologicalModel.seqProb_eq_integral_mul`,
  `Papers.arxiv_2502_15615.StateUpdatingOntologicalModel.seqProbFin_eq_integral_prod`,
  `Papers.arxiv_2502_15615.StateUpdatingOntologicalModel.noncontextual_expectation_prod_eq`,
  `Papers.arxiv_2502_15615.StateUpdatingOntologicalModel.expectation_add_eq`,
  `Papers.arxiv_2502_15615.StateUpdatingOntologicalModel.expectation_mul_eq`: Lemma 2
  (`lemma:ontologicalModel`).
- `Papers.arxiv_2502_15615.DeterministicOntologicalModel.expectation_eq`,
  `Papers.arxiv_2502_15615.DeterministicOntologicalModel.seqProbFin_eq_real_iInter`,
  `Papers.arxiv_2502_15615.DeterministicOntologicalModel.noncontextual_expectation_prod_eq`,
  `Papers.arxiv_2502_15615.DeterministicOntologicalModel.expectation_add_eq`,
  `Papers.arxiv_2502_15615.DeterministicOntologicalModel.expectation_mul_eq`: Corollary 1
  (`cor:DeterministicModel`).
- `Papers.arxiv_2502_15615.detCondMeasure`,
  `Papers.arxiv_2502_15615.DeterministicOntologicalModel.cond_prob_eq`,
  `Papers.arxiv_2502_15615.DeterministicOntologicalModel.cond_cond_eq`,
  `Papers.arxiv_2502_15615.DeterministicOntologicalModel.cond_biUnion_eq`: Lemma 3
  (`lemma:deterministicUpdate`).
- `Papers.arxiv_2502_15615.tvSupDist`, `Papers.arxiv_2502_15615.tvSupDist_eq_iSup_abs`,
  `Papers.arxiv_2502_15615.tvSupDist_detCondMeasure_eq_iInf`: Lemma 4
  (`lemma:variationDistance`).

## Source correspondence

- `main.tex` (`arXiv:2502.15615v3`):
  - Section 5 (`sec:omf`, `def:ontologicalModel`, Eqs. (45)–(47), `ll. 388–406`):
    `kernelCondMeasure`, `StateUpdatingOntologicalModel`.
  - Section 5.2 (`sec:detModels`, `def:detOntologicalModel`, Eqs. (54)–(55), `ll. 445–461`):
    `StateUpdatingOntologicalModel.IsDeterministic`, `DeterministicOntologicalModel`,
    `exists_stateUpdating_deterministic_iff_exists_deterministic`.
  - Section 6.1 & Appendix B (`lemma:ontologicalModel`, Eqs. (59)–(62), `ll. 492–514`,
    `ll. 825–876`): `expectation_funcCalc_eq`, `expectation_eq`, `seqProbFin_eq_integral_prod`,
    `noncontextual_expectation_prod_eq`, `expectation_jointFuncCalc_eq`, `expectation_add_eq`,
    `expectation_mul_eq`.
  - Section 6.1 & Appendix B (`cor:DeterministicModel`, Eqs. (63)–(65), `ll. 519–538`,
    `ll. 879–907`): `DeterministicOntologicalModel.expectation_eq`, `seqProbFin_eq_real_iInter`,
    `noncontextual_expectation_prod_eq`, `expectation_add_eq`, `expectation_mul_eq`.
  - Section 6.1 (`lemma:deterministicUpdate`, Eqs. (66)–(68), `ll. 543–560`):
    `detCondMeasure`, `cond_prob_eq`, `cond_cond_eq`, `cond_biUnion_eq`.
  - Section 7.2 & Appendix B (`eq:variationDistance`, `lemma:variationDistance`, Eqs. (72)–(73),
    `ll. 652–664`, `ll. 958–1014`): `tvSupDist`, `tvSupDist_eq_iSup_abs`,
    `tvSupDist_detCondMeasure_eq`, `tvSupDist_detCondMeasure_le`,
    `tvSupDist_detCondMeasure_eq_iInf`.

## Formalization Notes

None for Sections 5, 6.1, and 7.2.
-/

@[expose] public section

namespace Papers.arxiv_2502_15615

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section KernelConditioning

/-- Bayesian conditional update of a measure `μ` by a Markov kernel `κ` on a measurable set `Δ`:
$\tau_{[\hat{A} \in \Delta]}(\mu)(\Omega) = \int_\Omega
\frac{\kappa_\lambda(\Delta)}{\int_\Lambda \kappa_{\lambda'}(\Delta)\,\mu(d\lambda')}\,
\mu(d\lambda)$. -/
noncomputable def kernelCondMeasure {Λ β : Type*} [MeasurableSpace Λ] [MeasurableSpace β]
    (μ : Measure Λ) (κ : Kernel Λ β) (Δ : Set β) : Measure Λ :=
  (∫⁻ x, κ x Δ ∂μ)⁻¹ • μ.withDensity (fun x ↦ κ x Δ)

lemma kernelCondMeasure_def {Λ β : Type*} [MeasurableSpace Λ] [MeasurableSpace β]
    (μ : Measure Λ) (κ : Kernel Λ β) (Δ : Set β) :
    kernelCondMeasure μ κ Δ = (∫⁻ x, κ x Δ ∂μ)⁻¹ • μ.withDensity (fun x ↦ κ x Δ) :=
  rfl

lemma kernelCondMeasure_apply {Λ β : Type*} [MeasurableSpace Λ] [MeasurableSpace β]
    (μ : Measure Λ) (κ : Kernel Λ β) (Δ : Set β) {Ω : Set Λ} (hΩ : MeasurableSet Ω) :
    kernelCondMeasure μ κ Δ Ω = (∫⁻ x, κ x Δ ∂μ)⁻¹ * ∫⁻ x in Ω, κ x Δ ∂μ := by
  rw [kernelCondMeasure_def, _root_.smul_apply, smul_eq_mul, withDensity_apply _ hΩ]

lemma isProbabilityMeasure_kernelCondMeasure {Λ β : Type*} [MeasurableSpace Λ] [MeasurableSpace β]
    (μ : Measure Λ) [IsProbabilityMeasure μ] (κ : Kernel Λ β) [IsMarkovKernel κ]
    (Δ : Set β) (hpos : 0 < ∫⁻ x, κ x Δ ∂μ) :
    IsProbabilityMeasure (kernelCondMeasure μ κ Δ) := by
  refine ⟨?_⟩
  rw [kernelCondMeasure_apply μ κ Δ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∫⁻ x, κ x Δ ∂μ ≤ 1 := by
    calc
      ∫⁻ x, κ x Δ ∂μ ≤ ∫⁻ (_ : Λ), 1 ∂μ :=
        lintegral_mono fun x ↦ MeasureTheory.prob_le_one
      _ = 1 := by simp
  have hne_top : ∫⁻ x, κ x Δ ∂μ ≠ ∞ := (hle.trans_lt ENNReal.one_lt_top).ne
  exact ENNReal.inv_mul_cancel hpos.ne' hne_top

lemma integrable_kernel_real {Λ β : Type*} [MeasurableSpace Λ] [MeasurableSpace β]
    (μ : Measure Λ) [IsFiniteMeasure μ] (κ : Kernel Λ β) [IsMarkovKernel κ]
    {Δ : Set β} (hΔ : MeasurableSet Δ) :
    Integrable (fun x ↦ (κ x).real Δ) μ := by
  have hm : Measurable (fun x ↦ (κ x).real Δ) := (κ.measurable_coe hΔ).ennreal_toReal
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun x ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact MeasureTheory.measureReal_le_one

lemma lintegral_kernel_eq_ofReal_integral {Λ β : Type*} [MeasurableSpace Λ] [MeasurableSpace β]
    (μ : Measure Λ) [IsFiniteMeasure μ] (κ : Kernel Λ β) [IsMarkovKernel κ]
    {Δ : Set β} (hΔ : MeasurableSet Δ) :
    ∫⁻ x, κ x Δ ∂μ = ENNReal.ofReal (∫ x, (κ x).real Δ ∂μ) := by
  have hfin : ∀ x, κ x Δ ≠ ∞ := fun x ↦ measure_ne_top _ _
  have heq : (fun x ↦ κ x Δ) = fun x ↦ ENNReal.ofReal ((κ x).real Δ) := by
    funext x
    rw [measureReal_def, ENNReal.ofReal_toReal (hfin x)]
  rw [heq, ofReal_integral_eq_lintegral_ofReal (integrable_kernel_real μ κ hΔ)
    (ae_of_all μ fun _ ↦ measureReal_nonneg)]

lemma setLIntegral_kernel_eq_ofReal_setIntegral {Λ β : Type*} [MeasurableSpace Λ]
    [MeasurableSpace β] (μ : Measure Λ) [IsFiniteMeasure μ] (κ : Kernel Λ β) [IsMarkovKernel κ]
    {Δ : Set β} (hΔ : MeasurableSet Δ) (Ω : Set Λ) :
    ∫⁻ x in Ω, κ x Δ ∂μ = ENNReal.ofReal (∫ x in Ω, (κ x).real Δ ∂μ) := by
  have hfin : ∀ x, κ x Δ ≠ ∞ := fun x ↦ measure_ne_top _ _
  have heq : (fun x ↦ κ x Δ) = fun x ↦ ENNReal.ofReal ((κ x).real Δ) := by
    funext x
    rw [measureReal_def, ENNReal.ofReal_toReal (hfin x)]
  rw [heq, ofReal_integral_eq_lintegral_ofReal (integrable_kernel_real μ κ hΔ).integrableOn
    (ae_of_all _ fun _ ↦ measureReal_nonneg)]

lemma kernelCondMeasure_deterministic {Λ β : Type*} [MeasurableSpace Λ] [MeasurableSpace β]
    (μ : Measure Λ) (f : Λ → β) (hf : Measurable f) {Δ : Set β} (hΔ : MeasurableSet Δ) :
    kernelCondMeasure μ (Kernel.deterministic f hf) Δ = μ[|f ⁻¹' Δ] := by
  have hpre : MeasurableSet (f ⁻¹' Δ) := hf hΔ
  have hfun : (fun x ↦ Kernel.deterministic f hf x Δ) = (f ⁻¹' Δ).indicator 1 := by
    funext x
    rw [Kernel.deterministic_apply' hf x hΔ]
    by_cases hx : x ∈ f ⁻¹' Δ
    · simp [Set.mem_preimage.mp hx, hx]
    · simp [Set.mem_preimage.not.mp hx, hx]
  rw [kernelCondMeasure_def, hfun, withDensity_indicator_one hpre, lintegral_indicator_one hpre]
  rfl

end KernelConditioning

section OntologicalModelDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

/-- A state-updating ontological model for a scenario $\mathcal{O}_S \subseteq \mathcal{O}$ on a
measurable ontic space $\boldsymbol{\Lambda}$ consists of:
- `stateMeasure`: probability measures $\mu_{\hat{\rho}}$ representing quantum states $\hat{\rho}$,
- `obsKernel`: Markov kernels $\kappa_{(\cdot)}[\hat{A} \in \cdot]$ representing observables
  $\hat{A} \in \mathcal{O}_S$,
- `prob_eq`: Born-rule reproduction $P_{\hat{\rho}}[\hat{A} \in \Delta] = \int_\Lambda
  \kappa_\lambda[\hat{A} \in \Delta]\,\mu_{\hat{\rho}}(d\lambda)$,
- `update_eq`: Lüders state update translates to Bayesian conditioning
  $\mu_{T_{[\hat{A}\in\Delta]}(\hat{\rho})}(\Omega) = \int_\Omega
  \frac{\kappa_\lambda[\hat{A}\in\Delta]}{P_{\hat{\rho}}[\hat{A}\in\Delta]}\,
  \mu_{\hat{\rho}}(d\lambda)$. -/
structure StateUpdatingOntologicalModel (O_S : Set (Observable H))
    (Λ : Type*) [MeasurableSpace Λ] where
  /-- Probability measure $\mu_{\hat{\rho}}$ representing each quantum state $\hat{\rho}$. -/
  stateMeasure : QuantumState H → ProbabilityMeasure Λ
  /-- Markov kernel $\kappa_{(\cdot)}[\hat{A} \in \cdot]$ representing each observable
  $\hat{A} \in \mathcal{O}_S$. -/
  obsKernel : ∀ A : O_S, Kernel Λ (Spectrum A.1)
  /-- Every observable kernel is a Markov kernel. -/
  isMarkovKernel : ∀ A : O_S, IsMarkovKernel (obsKernel A)
  /-- Empirical Born-rule adequacy. -/
  prob_eq : ∀ (ρ : QuantumState H) (A : O_S) (Δ : Set (Spectrum A.1)),
    prob ρ A.1 Δ = ∫ x, (obsKernel A x).real Δ ∂(stateMeasure ρ : Measure Λ)
  /-- State-update conditionalization adequacy. -/
  update_eq : ∀ (ρ : QuantumState H) (A : O_S) (Δ : Set (Spectrum A.1))
      (hpos : 0 < prob ρ A.1 Δ) {Ω : Set Λ}, MeasurableSet Ω →
      (stateMeasure (ludersUpdate ρ A.1 Δ hpos) : Measure Λ).real Ω =
        ∫ x in Ω, (obsKernel A x).real Δ / prob ρ A.1 Δ ∂(stateMeasure ρ : Measure Λ)

attribute [instance] StateUpdatingOntologicalModel.isMarkovKernel

lemma StateUpdatingOntologicalModel.lintegral_obsKernel {O_S : Set (Observable H)}
    {Λ : Type*} [MeasurableSpace Λ] (M : StateUpdatingOntologicalModel O_S Λ)
    (ρ : QuantumState H) (A : O_S) (Δ : Set (Spectrum A.1)) :
    ∫⁻ x, M.obsKernel A x Δ ∂(M.stateMeasure ρ : Measure Λ) = ENNReal.ofReal (prob ρ A.1 Δ) := by
  rw [lintegral_kernel_eq_ofReal_integral (M.stateMeasure ρ : Measure Λ) (M.obsKernel A)
    (MeasurableSet.of_discrete (s := Δ)), ← M.prob_eq ρ A Δ]

lemma StateUpdatingOntologicalModel.stateMeasure_ludersUpdate {O_S : Set (Observable H)}
    {Λ : Type*} [MeasurableSpace Λ] (M : StateUpdatingOntologicalModel O_S Λ)
    (ρ : QuantumState H) (A : O_S) (Δ : Set (Spectrum A.1)) (hpos : 0 < prob ρ A.1 Δ) :
    (M.stateMeasure (ludersUpdate ρ A.1 Δ hpos) : Measure Λ) =
      kernelCondMeasure (M.stateMeasure ρ : Measure Λ) (M.obsKernel A) Δ := by
  have hΔ : MeasurableSet Δ := MeasurableSet.of_discrete (s := Δ)
  ext Ω hΩ
  rw [kernelCondMeasure_apply (M.stateMeasure ρ : Measure Λ) (M.obsKernel A) Δ hΩ,
    M.lintegral_obsKernel ρ A Δ,
    setLIntegral_kernel_eq_ofReal_setIntegral (M.stateMeasure ρ : Measure Λ) (M.obsKernel A) hΔ Ω]
  have h1 : (M.stateMeasure (ludersUpdate ρ A.1 Δ hpos) : Measure Λ) Ω =
      ENNReal.ofReal ((M.stateMeasure (ludersUpdate ρ A.1 Δ hpos) : Measure Λ).real Ω) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [h1, M.update_eq ρ A Δ hpos hΩ]
  have hint_eq :
      ∫ x in Ω, (M.obsKernel A x).real Δ / prob ρ A.1 Δ ∂(M.stateMeasure ρ : Measure Λ) =
        (prob ρ A.1 Δ)⁻¹ * ∫ x in Ω, (M.obsKernel A x).real Δ ∂(M.stateMeasure ρ : Measure Λ) := by
    simp_rw [div_eq_inv_mul]
    exact integral_const_mul _ _
  rw [hint_eq, ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), ENNReal.ofReal_inv_of_pos hpos]

/-- A state-updating ontological model is deterministic when every observable Markov kernel is
deterministic (`ProbabilityTheory.IsDeterministic`). -/
def StateUpdatingOntologicalModel.IsDeterministic {O_S : Set (Observable H)}
    {Λ : Type*} [MeasurableSpace Λ] (M : StateUpdatingOntologicalModel O_S Λ) : Prop :=
  ∀ A : O_S, ProbabilityTheory.IsDeterministic (M.obsKernel A)

lemma StateUpdatingOntologicalModel.isDeterministic_iff_zero_one {O_S : Set (Observable H)}
    {Λ : Type*} [MeasurableSpace Λ] (M : StateUpdatingOntologicalModel O_S Λ) :
    M.IsDeterministic ↔
      ∀ (A : O_S) (x : Λ) (α : Spectrum A.1),
        (M.obsKernel A x).real {α} = 0 ∨ (M.obsKernel A x).real {α} = 1 := by
  constructor
  · intro h A x α
    have h01 := (Kernel.isDeterministic_iff_isZeroOneMeasure (M.obsKernel A)).mp (h A) x
    rcases h01.zero_one₀ (MeasurableSet.of_discrete (s := {α})) with h0 | h1
    · left; simp [measureReal_def, h0]
    · right; simp [measureReal_def, h1]
  · intro h A
    classical
    rw [Kernel.isDeterministic_iff_isZeroOneMeasure]
    intro x
    refine ⟨fun Δ _ ↦ ?_⟩
    have hsum : (M.obsKernel A x) Δ = ∑ α : Spectrum A.1, if α ∈ Δ then M.obsKernel A x {α}
        else 0 := by
      have hfin : (M.obsKernel A x) Δ =
          ∑ α ∈ (Finset.univ.filter (· ∈ Δ)), M.obsKernel A x {α} := by
        rw [sum_measure_singleton]
        congr 1
        ext α
        simp
      rw [hfin, Finset.sum_filter]
    have h01 : ∀ α : Spectrum A.1, M.obsKernel A x {α} = 0 ∨ M.obsKernel A x {α} = 1 := by
      intro α
      rcases h A x α with h0 | h1
      · left
        have hne : M.obsKernel A x {α} ≠ ∞ := measure_ne_top _ _
        have h0' : (M.obsKernel A x {α}).toReal = 0 := h0
        exact (ENNReal.toReal_eq_zero_iff _).mp h0' |>.resolve_right hne
      · right
        have h1' : (M.obsKernel A x {α}).toReal = 1 := h1
        exact (ENNReal.toReal_eq_one_iff _).mp h1'
    have huniv : ∑ α : Spectrum A.1, M.obsKernel A x {α} = 1 := by
      have hu := measure_univ (μ := M.obsKernel A x)
      rw [← Finset.coe_univ (α := Spectrum A.1), ← sum_measure_singleton] at hu
      exact hu
    by_cases hex : ∃ α ∈ Δ, M.obsKernel A x {α} = 1
    · obtain ⟨α₀, hα₀Δ, hα₀1⟩ := hex
      have hother : ∀ α : Spectrum A.1, α ≠ α₀ → M.obsKernel A x {α} = 0 := by
        intro α hne
        by_contra hz
        have hα1 : M.obsKernel A x {α} = 1 := (h01 α).resolve_left hz
        have hge : (2 : ℝ≥0∞) ≤ ∑ β : Spectrum A.1, M.obsKernel A x {β} := by
          calc
            (2 : ℝ≥0∞) = M.obsKernel A x {α₀} + M.obsKernel A x {α} := by
              rw [hα₀1, hα1]; norm_num
            _ = ∑ β ∈ ({α₀, α} : Finset (Spectrum A.1)), M.obsKernel A x {β} := by
              rw [Finset.sum_pair hne.symm]
            _ ≤ ∑ β : Spectrum A.1, M.obsKernel A x {β} :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        rw [huniv] at hge
        norm_num at hge
      right
      rw [hsum]
      refine (Finset.sum_eq_single α₀ ?_ ?_).trans ?_
      · intro α _ hne
        rw [hother α hne, ite_self]
      · intro hmem
        exact absurd (Finset.mem_univ α₀) hmem
      · simp [hα₀Δ, hα₀1]
    · left
      push Not at hex
      rw [hsum]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      by_cases hαΔ : α ∈ Δ
      · simp [hαΔ, (h01 α).resolve_right (hex α hαΔ)]
      · simp [hαΔ]

/-- A deterministic state-updating ontological model assigns each observable
$\hat{A} \in \mathcal{O}_S$ a measurable random variable $f_{\hat{A}} : \Lambda \to
\sigma(\hat{A})$ such that Born probabilities and Lüders updates translate to preimages
$\Omega(\hat{A} \in \Delta) = f_{\hat{A}}^{-1}(\Delta)$ and conditional probability. -/
structure DeterministicOntologicalModel (O_S : Set (Observable H))
    (Λ : Type*) [MeasurableSpace Λ] where
  /-- Probability measure $\mu_{\hat{\rho}}$ representing each quantum state $\hat{\rho}$. -/
  stateMeasure : QuantumState H → ProbabilityMeasure Λ
  /-- Measurable value assignment $f_{\hat{A}} : \Lambda \to \sigma(\hat{A})$ for each
  $\hat{A} \in \mathcal{O}_S$. -/
  obsRV : ∀ A : O_S, Λ → Spectrum A.1
  /-- Measurability of $f_{\hat{A}}$. -/
  measurable_obsRV : ∀ A : O_S, Measurable (obsRV A)
  /-- Empirical Born-rule adequacy. -/
  prob_eq : ∀ (ρ : QuantumState H) (A : O_S) (Δ : Set (Spectrum A.1)),
    prob ρ A.1 Δ = (stateMeasure ρ : Measure Λ).real (obsRV A ⁻¹' Δ)
  /-- Conditional-probability state update. -/
  update_eq : ∀ (ρ : QuantumState H) (A : O_S) (Δ : Set (Spectrum A.1))
      (hpos : 0 < prob ρ A.1 Δ) {Ω : Set Λ}, MeasurableSet Ω →
      (stateMeasure (ludersUpdate ρ A.1 Δ hpos) : Measure Λ).real Ω =
        (stateMeasure ρ : Measure Λ).real (Ω ∩ obsRV A ⁻¹' Δ) / prob ρ A.1 Δ

/-- Conditional probability update operator $\tau_{[\hat{A} \in \Delta]}(\mu) \doteq
\mu(\cdot \mid f_{\hat{A}}^{-1}(\Delta))$ on a deterministic ontological model. -/
noncomputable def detCondMeasure {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (D : DeterministicOntologicalModel O_S Λ) (μ : Measure Λ) (A : O_S)
    (Δ : Set (Spectrum A.1)) : Measure Λ :=
  μ[|D.obsRV A ⁻¹' Δ]

lemma detCondMeasure_def {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (D : DeterministicOntologicalModel O_S Λ) (μ : Measure Λ) (A : O_S)
    (Δ : Set (Spectrum A.1)) :
    detCondMeasure D μ A Δ = μ[|D.obsRV A ⁻¹' Δ] :=
  rfl

lemma DeterministicOntologicalModel.stateMeasure_ludersUpdate_eq_cond
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (D : DeterministicOntologicalModel O_S Λ) (ρ : QuantumState H) (A : O_S)
    (Δ : Set (Spectrum A.1)) (hpos : 0 < prob ρ A.1 Δ) :
    (D.stateMeasure (ludersUpdate ρ A.1 Δ hpos) : Measure Λ) =
      detCondMeasure D (D.stateMeasure ρ : Measure Λ) A Δ := by
  have hpre : MeasurableSet (D.obsRV A ⁻¹' Δ) :=
    D.measurable_obsRV A (MeasurableSet.of_discrete (s := Δ))
  have hreal : (D.stateMeasure ρ : Measure Λ).real (D.obsRV A ⁻¹' Δ) = prob ρ A.1 Δ :=
    (D.prob_eq ρ A Δ).symm
  ext Ω hΩ
  rw [detCondMeasure_def, cond_apply hpre, Set.inter_comm]
  have hlhs : (D.stateMeasure (ludersUpdate ρ A.1 Δ hpos) : Measure Λ) Ω =
      ENNReal.ofReal ((D.stateMeasure (ludersUpdate ρ A.1 Δ hpos) : Measure Λ).real Ω) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hlhs, D.update_eq ρ A Δ hpos hΩ, ENNReal.ofReal_div_of_pos hpos, ← hreal,
    measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.div_eq_inv_mul]

/-- Converting a `DeterministicOntologicalModel` into a deterministic
`StateUpdatingOntologicalModel` via `Kernel.deterministic`. -/
noncomputable def DeterministicOntologicalModel.toStateUpdatingModel
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (D : DeterministicOntologicalModel O_S Λ) : StateUpdatingOntologicalModel O_S Λ where
  stateMeasure := D.stateMeasure
  obsKernel A := Kernel.deterministic (D.obsRV A) (D.measurable_obsRV A)
  isMarkovKernel _ := inferInstance
  prob_eq ρ A Δ := by
    have hpre : MeasurableSet (D.obsRV A ⁻¹' Δ) :=
      D.measurable_obsRV A (MeasurableSet.of_discrete (s := Δ))
    have hfun : (fun x ↦ (Kernel.deterministic (D.obsRV A) (D.measurable_obsRV A) x).real Δ) =
        (D.obsRV A ⁻¹' Δ).indicator (fun _ ↦ (1 : ℝ)) := by
      funext x
      rw [measureReal_def, Kernel.deterministic_apply' (D.measurable_obsRV A) x
        (MeasurableSet.of_discrete (s := Δ))]
      by_cases hx : x ∈ D.obsRV A ⁻¹' Δ
      · simp [Set.mem_preimage.mp hx, hx]
      · simp [Set.mem_preimage.not.mp hx, hx]
    rw [hfun, integral_indicator hpre, setIntegral_const, smul_eq_mul, mul_one, D.prob_eq ρ A Δ]
  update_eq ρ A Δ hpos Ω hΩ := by
    have hpre : MeasurableSet (D.obsRV A ⁻¹' Δ) :=
      D.measurable_obsRV A (MeasurableSet.of_discrete (s := Δ))
    have hfun : (fun x ↦ (Kernel.deterministic (D.obsRV A) (D.measurable_obsRV A) x).real Δ /
          prob ρ A.1 Δ) =
        (D.obsRV A ⁻¹' Δ).indicator (fun _ ↦ (prob ρ A.1 Δ)⁻¹) := by
      funext x
      rw [measureReal_def, Kernel.deterministic_apply' (D.measurable_obsRV A) x
        (MeasurableSet.of_discrete (s := Δ))]
      by_cases hx : x ∈ D.obsRV A ⁻¹' Δ
      · simp [Set.mem_preimage.mp hx, hx, div_eq_inv_mul]
      · simp [Set.mem_preimage.not.mp hx, hx]
    rw [hfun, setIntegral_indicator hpre, setIntegral_const, smul_eq_mul,
      ← div_eq_mul_inv, D.update_eq ρ A Δ hpos hΩ]

@[simp]
lemma DeterministicOntologicalModel.toStateUpdatingModel_stateMeasure
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (D : DeterministicOntologicalModel O_S Λ) :
    D.toStateUpdatingModel.stateMeasure = D.stateMeasure :=
  rfl

@[simp]
lemma DeterministicOntologicalModel.toStateUpdatingModel_obsKernel
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (D : DeterministicOntologicalModel O_S Λ) (A : O_S) :
    D.toStateUpdatingModel.obsKernel A = Kernel.deterministic (D.obsRV A) (D.measurable_obsRV A) :=
  rfl

lemma DeterministicOntologicalModel.toStateUpdatingModel_isDeterministic
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (D : DeterministicOntologicalModel O_S Λ) :
    D.toStateUpdatingModel.IsDeterministic := by
  intro A
  rw [D.toStateUpdatingModel_obsKernel A]
  infer_instance

/-- Constructing a `DeterministicOntologicalModel` from a deterministic
`StateUpdatingOntologicalModel` via `Kernel.IsDeterministic.exists_eq_deterministic`. -/
noncomputable def DeterministicOntologicalModel.ofIsDeterministic
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (M : StateUpdatingOntologicalModel O_S Λ) (hdet : M.IsDeterministic) :
    DeterministicOntologicalModel O_S Λ where
  stateMeasure := M.stateMeasure
  obsRV A :=
    (let _ : IsDeterministic (M.obsKernel A) := hdet A
    Kernel.IsDeterministic.exists_eq_deterministic (M.obsKernel A)).choose
  measurable_obsRV A :=
    (let _ : IsDeterministic (M.obsKernel A) := hdet A
    Kernel.IsDeterministic.exists_eq_deterministic (M.obsKernel A)).choose_spec.choose
  prob_eq ρ A Δ := by
    let _ : IsDeterministic (M.obsKernel A) := hdet A
    let hex := Kernel.IsDeterministic.exists_eq_deterministic (M.obsKernel A)
    let f := hex.choose
    have hf : Measurable f := hex.choose_spec.choose
    have hker : M.obsKernel A = Kernel.deterministic f hf := hex.choose_spec.choose_spec
    have hpre : MeasurableSet (f ⁻¹' Δ) := hf (MeasurableSet.of_discrete (s := Δ))
    have hfun : (fun x ↦ (M.obsKernel A x).real Δ) = (f ⁻¹' Δ).indicator (fun _ ↦ (1 : ℝ)) := by
      funext x
      rw [hker, measureReal_def,
        Kernel.deterministic_apply' hf x (MeasurableSet.of_discrete (s := Δ))]
      by_cases hx : x ∈ f ⁻¹' Δ
      · simp [Set.mem_preimage.mp hx, hx]
      · simp [Set.mem_preimage.not.mp hx, hx]
    rw [M.prob_eq ρ A Δ, hfun, integral_indicator hpre, setIntegral_const, smul_eq_mul, mul_one]
  update_eq ρ A Δ hpos Ω hΩ := by
    let _ : IsDeterministic (M.obsKernel A) := hdet A
    let hex := Kernel.IsDeterministic.exists_eq_deterministic (M.obsKernel A)
    let f := hex.choose
    have hf : Measurable f := hex.choose_spec.choose
    have hker : M.obsKernel A = Kernel.deterministic f hf := hex.choose_spec.choose_spec
    have hpre : MeasurableSet (f ⁻¹' Δ) := hf (MeasurableSet.of_discrete (s := Δ))
    have hfun : (fun x ↦ (M.obsKernel A x).real Δ / prob ρ A.1 Δ) =
        (f ⁻¹' Δ).indicator (fun _ ↦ (prob ρ A.1 Δ)⁻¹) := by
      funext x
      rw [hker, measureReal_def,
        Kernel.deterministic_apply' hf x (MeasurableSet.of_discrete (s := Δ))]
      by_cases hx : x ∈ f ⁻¹' Δ
      · simp [Set.mem_preimage.mp hx, hx, div_eq_inv_mul]
      · simp [Set.mem_preimage.not.mp hx, hx]
    rw [M.update_eq ρ A Δ hpos hΩ, hfun, setIntegral_indicator hpre, setIntegral_const, smul_eq_mul,
      ← div_eq_mul_inv]

/-- Equivalence between deterministic state-updating ontological models and random-variable
deterministic ontological models on any measurable ontic space $\boldsymbol{\Lambda}$. -/
theorem exists_stateUpdating_deterministic_iff_exists_deterministic
    (O_S : Set (Observable H)) (Λ : Type*) [MeasurableSpace Λ] :
    (∃ M : StateUpdatingOntologicalModel O_S Λ, M.IsDeterministic) ↔
      Nonempty (DeterministicOntologicalModel O_S Λ) := by
  constructor
  · rintro ⟨M, hdet⟩
    exact ⟨DeterministicOntologicalModel.ofIsDeterministic M hdet⟩
  · rintro ⟨D⟩
    exact ⟨D.toStateUpdatingModel, D.toStateUpdatingModel_isDeterministic⟩

end OntologicalModelDefs

section Lemma2AndCorollary1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

private lemma integral_fintype_prob {β : Type*} [MeasurableSpace β] [Fintype β]
    [MeasurableSingletonClass β] (ν : Measure β) [IsFiniteMeasure ν] (g : β → ℝ) :
    ∫ x, g x ∂ν = ∑ x : β, g x * ν.real {x} := by
  rw [integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- Expectation of any function $g(\hat{A})$ of $\hat{A} \in \mathcal{O}_S$ in a state-updating
ontological model. -/
theorem StateUpdatingOntologicalModel.expectation_funcCalc_eq
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (M : StateUpdatingOntologicalModel O_S Λ) (ρ : QuantumState H) (A : O_S)
    (g : Spectrum A.1 → ℝ) :
    expectation ρ (funcCalc A.1 g) =
      ∫ x, (∫ α : Spectrum A.1, g α ∂(M.obsKernel A x)) ∂(M.stateMeasure ρ : Measure Λ) := by
  rw [expectation_funcCalc]
  have hpt : ∀ α : Spectrum A.1,
      g α * probVal ρ A.1 α =
        ∫ x, g α * (M.obsKernel A x).real {α} ∂(M.stateMeasure ρ : Measure Λ) := by
    intro α
    rw [integral_const_mul, ← prob_singleton ρ A.1 α, M.prob_eq ρ A {α}]
  simp_rw [hpt]
  have hint : ∀ α : Spectrum A.1,
      Integrable (fun x ↦ g α * (M.obsKernel A x).real {α}) (M.stateMeasure ρ : Measure Λ) :=
    fun α ↦ (integrable_kernel_real (M.stateMeasure ρ : Measure Λ) (M.obsKernel A)
      (MeasurableSet.of_discrete (s := {α}))).const_mul (g α)
  rw [← integral_finsetSum Finset.univ fun α _ ↦ hint α]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [integral_fintype_prob (M.obsKernel A x) g]

/-- Expectation of an observable $\hat{A} \in \mathcal{O}_S$ in a state-updating ontological
model. -/
theorem StateUpdatingOntologicalModel.expectation_eq
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (M : StateUpdatingOntologicalModel O_S Λ) (ρ : QuantumState H) (A : O_S) :
    expectation ρ A.1 =
      ∫ x, (∫ α : Spectrum A.1, α.val ∂(M.obsKernel A x)) ∂(M.stateMeasure ρ : Measure Λ) := by
  conv_lhs => rw [← funcCalc_val A.1]
  exact M.expectation_funcCalc_eq ρ A Spectrum.val

private lemma seqProbFin_eq_integral_prod_aux :
    ∀ {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
      (M : StateUpdatingOntologicalModel O_S Λ) {m : ℕ}
      (ρ : QuantumState H) (A : Fin m → O_S) (Δ : ∀ i : Fin m, Set (Spectrum (A i).1)),
      seqProbFin ρ (fun i ↦ (A i).1) Δ =
        ∫ x, ∏ i : Fin m, (M.obsKernel (A i) x).real (Δ i) ∂(M.stateMeasure ρ : Measure Λ)
  | _, _, _, _, 0, _, _, _ => by simp
  | _, Λ, _, M, m + 1, ρ, A, Δ => by
    let p₀ : ℝ := prob ρ (A 0).1 (Δ 0)
    have hprod_split :
        (fun x ↦ ∏ i : Fin (m + 1), (M.obsKernel (A i) x).real (Δ i)) =
          fun x ↦ (M.obsKernel (A 0) x).real (Δ 0) *
            ∏ i : Fin m, (M.obsKernel (A i.succ) x).real (Δ i.succ) := by
      funext x
      exact Fin.prod_univ_succ fun i ↦ (M.obsKernel (A i) x).real (Δ i)
    rw [hprod_split]
    by_cases h0 : 0 < p₀
    · rw [seqProbFin_succ_of_pos ρ (fun i ↦ (A i).1) Δ h0]
      let ρ' := ludersUpdate ρ (A 0).1 (Δ 0) h0
      have ih := seqProbFin_eq_integral_prod_aux M ρ' (fun i ↦ A i.succ) (fun i ↦ Δ i.succ)
      rw [ih, M.stateMeasure_ludersUpdate ρ (A 0) (Δ 0) h0, kernelCondMeasure_def]
      let μ : Measure Λ := (M.stateMeasure ρ : Measure Λ)
      let κ := M.obsKernel (A 0)
      have hΔ0 : MeasurableSet (Δ 0) := MeasurableSet.of_discrete (s := Δ 0)
      have hl : ∫⁻ x, κ x (Δ 0) ∂μ = ENNReal.ofReal p₀ := M.lintegral_obsKernel ρ (A 0) (Δ 0)
      let g : Λ → ℝ := fun x ↦ ∏ i : Fin m, (M.obsKernel (A i.succ) x).real (Δ i.succ)
      have hw : ((∫⁻ x, κ x (Δ 0) ∂μ)⁻¹ • μ.withDensity (fun x ↦ κ x (Δ 0))) =
          μ.withDensity (fun x ↦ ENNReal.ofReal (p₀⁻¹ * (κ x).real (Δ 0))) := by
        rw [hl, ← ENNReal.ofReal_inv_of_pos h0]
        ext Ω hΩ
        rw [_root_.smul_apply, smul_eq_mul, withDensity_apply _ hΩ, withDensity_apply _ hΩ,
          ← lintegral_const_mul _ (κ.measurable_coe hΔ0)]
        refine lintegral_congr fun x ↦ ?_
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr h0.le), measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      change p₀ * ∫ x, g x ∂((∫⁻ x, κ x (Δ 0) ∂μ)⁻¹ • μ.withDensity (fun x ↦ κ x (Δ 0))) =
        ∫ x, (κ x).real (Δ 0) * g x ∂μ
      rw [hw]
      have hmeas_w : Measurable (fun x ↦ ENNReal.ofReal (p₀⁻¹ * (κ x).real (Δ 0))) :=
        ((κ.measurable_coe hΔ0).ennreal_toReal.const_mul p₀⁻¹).ennreal_ofReal
      have hlt_top : ∀ᵐ x ∂μ, ENNReal.ofReal (p₀⁻¹ * (κ x).real (Δ 0)) < ∞ :=
        ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top
      rw [integral_withDensity_eq_integral_toReal_smul hmeas_w hlt_top]
      have hsmul :
          (fun x ↦ (ENNReal.ofReal (p₀⁻¹ * (κ x).real (Δ 0))).toReal • g x) =
            fun x ↦ p₀⁻¹ * ((κ x).real (Δ 0) * g x) := by
        funext x
        rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr h0.le) measureReal_nonneg),
          smul_eq_mul, mul_assoc]
      rw [hsmul, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
    · have hz : p₀ = 0 := le_antisymm (not_lt.mp h0) (prob_nonneg _ _ _)
      rw [seqProbFin_succ_of_eq_zero ρ (fun i ↦ (A i).1) Δ hz]
      have hae0 :
          (fun x ↦ (M.obsKernel (A 0) x).real (Δ 0)) =ᵐ[(M.stateMeasure ρ : Measure Λ)] 0 := by
        rw [← integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
          (integrable_kernel_real _ _ (MeasurableSet.of_discrete (s := Δ 0))),
          ← M.prob_eq ρ (A 0) (Δ 0)]
        exact hz
      symm
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae0] with x hx
      have hx' : (M.obsKernel (A 0) x).real (Δ 0) = 0 := hx
      simp [hx']

/-- Sequential product representation in any `StateUpdatingOntologicalModel` for arbitrary
observable pairs:
$P_{\hat{\rho}}[\hat{A} \in \Delta, \hat{B} \in \Gamma'] =
\int_\Lambda \kappa_\lambda[\hat{A} \in \Delta] \kappa_\lambda[\hat{B} \in \Gamma']\,
\mu_{\hat{\rho}}(d\lambda)$. -/
theorem StateUpdatingOntologicalModel.seqProb_eq_integral_mul
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (M : StateUpdatingOntologicalModel O_S Λ) (ρ : QuantumState H) (A B : O_S)
    (Δ : Set (Spectrum A.1)) (Γ' : Set (Spectrum B.1)) :
    seqProb ρ A.1 Δ B.1 Γ' =
      ∫ x, (M.obsKernel A x).real Δ * (M.obsKernel B x).real Γ'
        ∂(M.stateMeasure ρ : Measure Λ) := by
  let Aseq : Fin 2 → O_S := fun i ↦ match i with | ⟨0, _⟩ => A | ⟨1, _⟩ => B
  let Δseq : ∀ i : Fin 2, Set (Spectrum (Aseq i).1) :=
    fun i ↦ match i with | ⟨0, _⟩ => Δ | ⟨1, _⟩ => Γ'
  have h2 : seqProbFin ρ (fun i ↦ (Aseq i).1) Δseq =
      seqProbFin ρ (twoObs A.1 B.1) (twoSets Δ Γ') := rfl
  rw [← seqProbFin_two, ← h2, seqProbFin_eq_integral_prod_aux M ρ Aseq Δseq]
  simp [Aseq, Δseq, Fin.prod_univ_two]

/-- Sequential measurement probabilities in any state-updating ontological model factor as the
ontic integral of product kernel probabilities. -/
theorem StateUpdatingOntologicalModel.seqProbFin_eq_integral_prod
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (M : StateUpdatingOntologicalModel O_S Λ) {m : ℕ} (ρ : QuantumState H)
    (A : Fin m → O_S) (Δ : ∀ i : Fin m, Set (Spectrum (A i).1)) :
    seqProbFin ρ (fun i ↦ (A i).1) Δ =
      ∫ x, ∏ i : Fin m, (M.obsKernel (A i) x).real (Δ i) ∂(M.stateMeasure ρ : Measure Λ) :=
  seqProbFin_eq_integral_prod_aux M ρ A Δ

/-- Kochen–Specker noncontextuality for state-updating models: for pairwise compatible observables
$\hat{A}_0, \dots, \hat{A}_{m-1} \in \mathcal{O}_S$, the joint spectral projection expectation
factorizes over ontic states. -/
theorem StateUpdatingOntologicalModel.noncontextual_expectation_prod_eq
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (M : StateUpdatingOntologicalModel O_S Λ) {m : ℕ} (ρ : QuantumState H)
    (A : Fin m → O_S) (hcompat : Pairwise (fun i j ↦ Compatible (A i).1 (A j).1))
    (Δ : ∀ i : Fin m, Set (Spectrum (A i).1)) :
    expectation ρ
        ⟨seqProjProd (fun i ↦ (A i).1) Δ,
          seqProjProd_isSelfAdjoint (fun i ↦ (A i).1) hcompat Δ⟩ =
      ∫ x, ∏ i : Fin m, (M.obsKernel (A i) x).real (Δ i) ∂(M.stateMeasure ρ : Measure Λ) := by
  rw [← seqProbFin_eq_expectation_prod_of_pairwise_commute ρ (fun i ↦ (A i).1) hcompat Δ]
  exact M.seqProbFin_eq_integral_prod ρ A Δ

/-- Bivariate expectation formula $\langle g(\hat{A}, \hat{B}) \rangle_{\hat{\rho}}$ in a
state-updating ontological model for compatible observables $\hat{A}, \hat{B} \in \mathcal{O}_S$. -/
theorem StateUpdatingOntologicalModel.expectation_jointFuncCalc_eq
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (M : StateUpdatingOntologicalModel O_S Λ) (ρ : QuantumState H)
    (A B : O_S) (hAB : Compatible A.1 B.1) (g : Spectrum A.1 → Spectrum B.1 → ℝ) :
    expectation ρ (jointFuncCalc A.1 B.1 hAB g) =
      ∫ x, (∫ α : Spectrum A.1, (∫ β : Spectrum B.1, g α β ∂(M.obsKernel B x))
        ∂(M.obsKernel A x)) ∂(M.stateMeasure ρ : Measure Λ) := by
  rw [expectation_jointFuncCalc]
  have hval : ∀ α : Spectrum A.1, ∀ β : Spectrum B.1,
      g α β * seqProbVal ρ A.1 α B.1 β =
        ∫ x, g α β * ((M.obsKernel A x).real {α} * (M.obsKernel B x).real {β})
          ∂(M.stateMeasure ρ : Measure Λ) := by
    intro α β
    rw [integral_const_mul, ← seqProb_singleton, M.seqProb_eq_integral_mul ρ A B {α} {β}]
  simp_rw [hval]
  have hint : ∀ (α : Spectrum A.1) (β : Spectrum B.1),
      Integrable (fun x ↦ g α β * ((M.obsKernel A x).real {α} * (M.obsKernel B x).real {β}))
        (M.stateMeasure ρ : Measure Λ) := by
    intro α β
    have hmeas : Measurable (fun x ↦ (M.obsKernel A x).real {α} * (M.obsKernel B x).real {β}) :=
      ((M.obsKernel A).measurable_coe (MeasurableSet.of_discrete)).ennreal_toReal.mul
        ((M.obsKernel B).measurable_coe (MeasurableSet.of_discrete)).ennreal_toReal
    refine (Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)).const_mul _
    rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
    exact (mul_le_of_le_one_left measureReal_nonneg
      MeasureTheory.measureReal_le_one).trans MeasureTheory.measureReal_le_one
  have hsum_in : ∀ α : Spectrum A.1,
      (∑ β : Spectrum B.1,
        ∫ x, g α β * ((M.obsKernel A x).real {α} * (M.obsKernel B x).real {β})
          ∂(M.stateMeasure ρ : Measure Λ)) =
        ∫ x, ∑ β : Spectrum B.1,
          g α β * ((M.obsKernel A x).real {α} * (M.obsKernel B x).real {β})
          ∂(M.stateMeasure ρ : Measure Λ) :=
    fun α ↦ (integral_finsetSum Finset.univ fun β _ ↦ hint α β).symm
  simp_rw [hsum_in]
  have hint_out : ∀ α : Spectrum A.1,
      Integrable (fun x ↦ ∑ β : Spectrum B.1,
        g α β * ((M.obsKernel A x).real {α} * (M.obsKernel B x).real {β}))
        (M.stateMeasure ρ : Measure Λ) :=
    fun α ↦ integrable_finsetSum Finset.univ fun β _ ↦ hint α β
  rw [← integral_finsetSum Finset.univ fun α _ ↦ hint_out α]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [integral_fintype_prob (M.obsKernel A x)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_fintype_prob (M.obsKernel B x), Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  ring

/-- Sum expectation rule in a state-updating ontological model: for compatible
$\hat{A}, \hat{B} \in \mathcal{O}_S$,
$\langle \hat{A} + \hat{B} \rangle_{\hat{\rho}} = \int_\Lambda \int_{\sigma(\hat{A})}
\int_{\sigma(\hat{B})} (\alpha + \beta)\,\kappa_\lambda[\hat{B}\in d\beta]\,
\kappa_\lambda[\hat{A}\in d\alpha]\,\mu_{\hat{\rho}}(d\lambda)$. -/
theorem StateUpdatingOntologicalModel.expectation_add_eq
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (M : StateUpdatingOntologicalModel O_S Λ) (ρ : QuantumState H)
    (A B : O_S) (hAB : Compatible A.1 B.1) :
    expectation ρ ⟨A.1.1 + B.1.1, A.1.2.add B.1.2⟩ =
      ∫ x, (∫ α : Spectrum A.1, (∫ β : Spectrum B.1, α.val + β.val ∂(M.obsKernel B x))
        ∂(M.obsKernel A x)) ∂(M.stateMeasure ρ : Measure Λ) := by
  have heq : jointFuncCalc A.1 B.1 hAB (fun α β ↦ α.val + β.val) =
      ⟨A.1.1 + B.1.1, A.1.2.add B.1.2⟩ :=
    Observable.ext (jointFuncCalc_add A.1 B.1 hAB)
  rw [← heq]
  exact M.expectation_jointFuncCalc_eq ρ A B hAB (fun α β ↦ α.val + β.val)

/-- Product expectation rule in a state-updating ontological model: for compatible
$\hat{A}, \hat{B} \in \mathcal{O}_S$,
$\langle \hat{A}\hat{B} \rangle_{\hat{\rho}} = \int_\Lambda \int_{\sigma(\hat{A})}
\int_{\sigma(\hat{B})} \alpha\beta\,\kappa_\lambda[\hat{B}\in d\beta]\,
\kappa_\lambda[\hat{A}\in d\alpha]\,\mu_{\hat{\rho}}(d\lambda)$. -/
theorem StateUpdatingOntologicalModel.expectation_mul_eq
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (M : StateUpdatingOntologicalModel O_S Λ) (ρ : QuantumState H)
    (A B : O_S) (hAB : Compatible A.1 B.1) :
    expectation ρ ⟨A.1.1 * B.1.1, hAB.isSelfAdjoint_mul⟩ =
      ∫ x, (∫ α : Spectrum A.1, (∫ β : Spectrum B.1, α.val * β.val ∂(M.obsKernel B x))
        ∂(M.obsKernel A x)) ∂(M.stateMeasure ρ : Measure Λ) := by
  have heq : jointFuncCalc A.1 B.1 hAB (fun α β ↦ α.val * β.val) =
      ⟨A.1.1 * B.1.1, hAB.isSelfAdjoint_mul⟩ :=
    Observable.ext (jointFuncCalc_mul A.1 B.1 hAB)
  rw [← heq]
  exact M.expectation_jointFuncCalc_eq ρ A B hAB (fun α β ↦ α.val * β.val)

/-- Observable expectation in a deterministic model:
$\langle \hat{A} \rangle_{\hat{\rho}} = \int_\Lambda
f_{\hat{A}}(\lambda)\,\mu_{\hat{\rho}}(d\lambda)$. -/
theorem DeterministicOntologicalModel.expectation_eq
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (D : DeterministicOntologicalModel O_S Λ) (ρ : QuantumState H) (A : O_S) :
    expectation ρ A.1 = ∫ x, (D.obsRV A x).val ∂(D.stateMeasure ρ : Measure Λ) := by
  rw [D.toStateUpdatingModel.expectation_eq ρ A, D.toStateUpdatingModel_stateMeasure]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [D.toStateUpdatingModel_obsKernel A, Kernel.deterministic_apply, integral_dirac]

/-- Sequential joint probabilities in a deterministic model equal
$\mu_{\hat{\rho}}(\bigcap_{i=0}^{m-1} f_{\hat{A}_i}^{-1}(\Delta_i))$. -/
theorem DeterministicOntologicalModel.seqProbFin_eq_real_iInter
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (D : DeterministicOntologicalModel O_S Λ) {m : ℕ} (ρ : QuantumState H)
    (A : Fin m → O_S) (Δ : ∀ i : Fin m, Set (Spectrum (A i).1)) :
    seqProbFin ρ (fun i ↦ (A i).1) Δ =
      (D.stateMeasure ρ : Measure Λ).real (⋂ i : Fin m, D.obsRV (A i) ⁻¹' Δ i) := by
  rw [D.toStateUpdatingModel.seqProbFin_eq_integral_prod ρ A Δ,
    D.toStateUpdatingModel_stateMeasure]
  have hpre : MeasurableSet (⋂ i : Fin m, D.obsRV (A i) ⁻¹' Δ i) :=
    MeasurableSet.iInter fun i ↦ D.measurable_obsRV (A i) (MeasurableSet.of_discrete (s := Δ i))
  have hfun :
      (fun x ↦ ∏ i : Fin m, (D.toStateUpdatingModel.obsKernel (A i) x).real (Δ i)) =
        (⋂ i : Fin m, D.obsRV (A i) ⁻¹' Δ i).indicator (fun _ ↦ (1 : ℝ)) := by
    funext x
    by_cases hmem : x ∈ ⋂ i : Fin m, D.obsRV (A i) ⁻¹' Δ i
    · rw [Set.indicator_of_mem hmem]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hi : D.obsRV (A i) x ∈ Δ i := Set.mem_iInter.mp hmem i
      rw [D.toStateUpdatingModel_obsKernel (A i), measureReal_def,
        Kernel.deterministic_apply' (D.measurable_obsRV (A i)) x (MeasurableSet.of_discrete)]
      simp [hi]
    · rw [Set.indicator_of_notMem hmem]
      obtain ⟨i, hi⟩ : ∃ i : Fin m, D.obsRV (A i) x ∉ Δ i := by
        simpa [Set.mem_iInter] using hmem
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [D.toStateUpdatingModel_obsKernel (A i), measureReal_def,
        Kernel.deterministic_apply' (D.measurable_obsRV (A i)) x (MeasurableSet.of_discrete)]
      simp [hi]
  rw [hfun, integral_indicator hpre, setIntegral_const, smul_eq_mul, mul_one]

/-- Kochen–Specker noncontextuality for deterministic models: for pairwise compatible observables
$\hat{A}_0, \dots, \hat{A}_{m-1} \in \mathcal{O}_S$, the joint spectral projection expectation
equals $\mu_{\hat{\rho}}(\bigcap_{i=0}^{m-1} f_{\hat{A}_i}^{-1}(\Delta_i))$. -/
theorem DeterministicOntologicalModel.noncontextual_expectation_prod_eq
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (D : DeterministicOntologicalModel O_S Λ) {m : ℕ} (ρ : QuantumState H)
    (A : Fin m → O_S) (hcompat : Pairwise (fun i j ↦ Compatible (A i).1 (A j).1))
    (Δ : ∀ i : Fin m, Set (Spectrum (A i).1)) :
    expectation ρ
        ⟨seqProjProd (fun i ↦ (A i).1) Δ,
          seqProjProd_isSelfAdjoint (fun i ↦ (A i).1) hcompat Δ⟩ =
      (D.stateMeasure ρ : Measure Λ).real (⋂ i : Fin m, D.obsRV (A i) ⁻¹' Δ i) := by
  rw [← seqProbFin_eq_expectation_prod_of_pairwise_commute ρ (fun i ↦ (A i).1) hcompat Δ]
  exact D.seqProbFin_eq_real_iInter ρ A Δ

/-- Sum expectation rule in a deterministic model: for compatible
$\hat{A}, \hat{B} \in \mathcal{O}_S$,
$\langle \hat{A} + \hat{B} \rangle_{\hat{\rho}} = \int_\Lambda (f_{\hat{A}}(\lambda) +
f_{\hat{B}}(\lambda))\,\mu_{\hat{\rho}}(d\lambda)$. -/
theorem DeterministicOntologicalModel.expectation_add_eq
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (D : DeterministicOntologicalModel O_S Λ) (ρ : QuantumState H)
    (A B : O_S) (hAB : Compatible A.1 B.1) :
    expectation ρ ⟨A.1.1 + B.1.1, A.1.2.add B.1.2⟩ =
      ∫ x, ((D.obsRV A x).val + (D.obsRV B x).val) ∂(D.stateMeasure ρ : Measure Λ) := by
  rw [D.toStateUpdatingModel.expectation_add_eq ρ A B hAB, D.toStateUpdatingModel_stateMeasure]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [D.toStateUpdatingModel_obsKernel A, D.toStateUpdatingModel_obsKernel B]
  simp_rw [Kernel.deterministic_apply, integral_dirac]

/-- Product expectation rule in a deterministic model: for compatible
$\hat{A}, \hat{B} \in \mathcal{O}_S$,
$\langle \hat{A}\hat{B} \rangle_{\hat{\rho}} = \int_\Lambda f_{\hat{A}}(\lambda) \cdot
f_{\hat{B}}(\lambda)\,\mu_{\hat{\rho}}(d\lambda)$. -/
theorem DeterministicOntologicalModel.expectation_mul_eq
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (D : DeterministicOntologicalModel O_S Λ) (ρ : QuantumState H)
    (A B : O_S) (hAB : Compatible A.1 B.1) :
    expectation ρ ⟨A.1.1 * B.1.1, hAB.isSelfAdjoint_mul⟩ =
      ∫ x, ((D.obsRV A x).val * (D.obsRV B x).val) ∂(D.stateMeasure ρ : Measure Λ) := by
  rw [D.toStateUpdatingModel.expectation_mul_eq ρ A B hAB, D.toStateUpdatingModel_stateMeasure]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [D.toStateUpdatingModel_obsKernel A, D.toStateUpdatingModel_obsKernel B]
  simp_rw [Kernel.deterministic_apply, integral_dirac]

end Lemma2AndCorollary1

section Lemma3DeterministicUpdate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

/-- Conditional-update probability of the same observable in a deterministic model:
$P_{\tau_{[\hat{A}\in\Delta]}(\mu)}[\hat{A} \in \Delta'] =
P_\mu[\hat{A} \in \Delta \cap \Delta'] / P_\mu[\hat{A} \in \Delta]$. -/
theorem DeterministicOntologicalModel.cond_prob_eq
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (D : DeterministicOntologicalModel O_S Λ) (μ : ProbabilityMeasure Λ)
    (A : O_S) (Δ Δ' : Set (Spectrum A.1)) :
    (detCondMeasure D (μ : Measure Λ) A Δ).real (D.obsRV A ⁻¹' Δ') =
      (μ : Measure Λ).real (D.obsRV A ⁻¹' (Δ ∩ Δ')) /
        (μ : Measure Λ).real (D.obsRV A ⁻¹' Δ) := by
  have hpre : MeasurableSet (D.obsRV A ⁻¹' Δ) :=
    D.measurable_obsRV A (MeasurableSet.of_discrete (s := Δ))
  rw [detCondMeasure_def, measureReal_def, cond_apply hpre, ENNReal.toReal_mul, ENNReal.toReal_inv,
    Set.preimage_inter, ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

/-- Sequential composition of deterministic conditioning updates on the same observable:
$(\tau_{[\hat{A}\in\Delta']} \circ \tau_{[\hat{A}\in\Delta]})(\mu) =
\tau_{[\hat{A}\in\Delta' \cap \Delta]}(\mu)$. -/
theorem DeterministicOntologicalModel.cond_cond_eq
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (D : DeterministicOntologicalModel O_S Λ) (μ : ProbabilityMeasure Λ)
    (A : O_S) (Δ Δ' : Set (Spectrum A.1)) :
    detCondMeasure D (detCondMeasure D (μ : Measure Λ) A Δ) A Δ' =
      detCondMeasure D (μ : Measure Λ) A (Δ' ∩ Δ) := by
  have h1 : MeasurableSet (D.obsRV A ⁻¹' Δ) :=
    D.measurable_obsRV A (MeasurableSet.of_discrete (s := Δ))
  have h2 : MeasurableSet (D.obsRV A ⁻¹' Δ') :=
    D.measurable_obsRV A (MeasurableSet.of_discrete (s := Δ'))
  simp_rw [detCondMeasure_def]
  rw [cond_cond_eq_cond_inter' h1 h2 (measure_ne_top _ _), Set.preimage_inter,
    Set.inter_comm (D.obsRV A ⁻¹' Δ') _]

/-- Total-probability convex decomposition of
$\tau_{[\hat{A} \in \bigcup_{i \in s} \Delta_i]}(\mu)$ over pairwise disjoint
$\Delta_i \subseteq \sigma(\hat{A})$. -/
theorem DeterministicOntologicalModel.cond_biUnion_eq
    {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ] {ι : Type*}
    (D : DeterministicOntologicalModel O_S Λ) (μ : ProbabilityMeasure Λ)
    (A : O_S) (s : Finset ι) (Δ : ι → Set (Spectrum A.1))
    (hdisj : (s : Set ι).PairwiseDisjoint Δ) :
    detCondMeasure D (μ : Measure Λ) A (⋃ i ∈ s, Δ i) =
      ∑ i ∈ s, (detCondMeasure D (μ : Measure Λ) A (⋃ j ∈ s, Δ j)) (D.obsRV A ⁻¹' Δ i) •
        detCondMeasure D (μ : Measure Λ) A (Δ i) := by
  classical
  let E : ι → Set Λ := fun i ↦ D.obsRV A ⁻¹' Δ i
  let U : Set Λ := D.obsRV A ⁻¹' (⋃ i ∈ s, Δ i)
  have hE : ∀ i, MeasurableSet (E i) :=
    fun i ↦ D.measurable_obsRV A (MeasurableSet.of_discrete (s := Δ i))
  have hU : MeasurableSet U :=
    D.measurable_obsRV A (MeasurableSet.of_discrete (s := ⋃ i ∈ s, Δ i))
  have hU_eq : U = ⋃ i ∈ s, E i := by simp [U, E]
  have hdisjE : (s : Set ι).PairwiseDisjoint E := fun i hi j hj hij ↦ (hdisj hi hj hij).preimage _
  ext Ω hΩ
  simp_rw [detCondMeasure_def]
  rw [FunLike.coe_sum, Finset.sum_apply, cond_apply hU]
  have hinter : U ∩ Ω = ⋃ i ∈ s, (E i ∩ Ω) := by
    rw [hU_eq, Set.iUnion₂_inter]
  have hdisj_inter : (s : Set ι).PairwiseDisjoint (fun i ↦ E i ∩ Ω) :=
    fun i hi j hj hij ↦ (hdisjE hi hj hij).mono Set.inter_subset_left Set.inter_subset_left
  rw [hinter, measure_biUnion_finset hdisj_inter fun i _ ↦ (hE i).inter hΩ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul, cond_apply hU, cond_apply (hE i)]
  have hUE : U ∩ E i = E i := Set.inter_eq_right.mpr (by
    rw [hU_eq]; exact Set.subset_biUnion_of_mem hi)
  rw [hUE]
  by_cases hμEi : (μ : Measure Λ) (E i) = 0
  · have hzero : (μ : Measure Λ) (E i ∩ Ω) = 0 :=
      measure_mono_null Set.inter_subset_left hμEi
    simp [hμEi, hzero]
  · rw [mul_assoc ((μ : Measure Λ) U)⁻¹ ((μ : Measure Λ) (E i)),
      ← mul_assoc ((μ : Measure Λ) (E i)),
      ENNReal.mul_inv_cancel hμEi (measure_ne_top _ _), one_mul]

end Lemma3DeterministicUpdate

section Lemma4VariationDistance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [CompleteSpace H]

/-- Total variation distance in the paper's normalization:
$\|\mu - \nu\| \doteq \sup_{\Omega \in \mathcal{A}} |\mu(\Omega) - \nu(\Omega)|
= \frac{1}{2} \mathrm{tvDist}(\mu, \nu)$. -/
noncomputable def tvSupDist {Λ : Type*} [MeasurableSpace Λ] (μ ν : Measure Λ) : ℝ :=
  (1 / 2 : ℝ) * tvDist μ ν

lemma tvSupDist_def {Λ : Type*} [MeasurableSpace Λ] (μ ν : Measure Λ) :
    tvSupDist μ ν = (1 / 2 : ℝ) * tvDist μ ν :=
  rfl

lemma tvSupDist_nonneg {Λ : Type*} [MeasurableSpace Λ] (μ ν : Measure Λ) :
    0 ≤ tvSupDist μ ν := by
  rw [tvSupDist_def]
  exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg

lemma tvSupDist_comm {Λ : Type*} [MeasurableSpace Λ] (μ ν : Measure Λ) :
    tvSupDist μ ν = tvSupDist ν μ := by
  rw [tvSupDist_def, tvSupDist_def, tvDist, tvDist, etvDist_comm]

/-- Equivalence between `tvSupDist μ ν` and the supremum
$\sup_{\Omega \in \mathcal{A}} |\mu(\Omega) - \nu(\Omega)|$ for probability measures. -/
theorem tvSupDist_eq_iSup_abs {Λ : Type*} [MeasurableSpace Λ] (μ ν : Measure Λ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvSupDist μ ν = ⨆ (Ω : Set Λ) (_ : MeasurableSet Ω), |μ.real Ω - ν.real Ω| := by
  have heq : μ Set.univ = ν Set.univ := by simp
  have hetv : etvDist μ ν = 2 * ⨆ (Ω : Set Λ) (_ : MeasurableSet Ω), μ Ω - ν Ω :=
    etvDist_eq_two_mul_iSup_sub heq
  have htv : tvSupDist μ ν = (⨆ (Ω : Set Λ) (_ : MeasurableSet Ω), μ Ω - ν Ω).toReal := by
    rw [tvSupDist_def, tvDist, hetv, ENNReal.toReal_mul]
    simp [ENNReal.toReal_ofNat]
  have hbdd_outer :
      BddAbove (Set.range fun Ω : Set Λ ↦ ⨆ (_ : MeasurableSet Ω), |μ.real Ω - ν.real Ω|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨Ω, rfl⟩
    dsimp only
    by_cases hΩ : MeasurableSet Ω
    · simp only [hΩ, ciSup_pos]
      have h1 : |μ.real Ω - ν.real Ω| ≤ |μ.real Ω| + |ν.real Ω| := abs_sub _ _
      have h2 : |μ.real Ω| ≤ 1 := by
        rw [abs_of_nonneg measureReal_nonneg]; exact MeasureTheory.measureReal_le_one
      have h3 : |ν.real Ω| ≤ 1 := by
        rw [abs_of_nonneg measureReal_nonneg]; exact MeasureTheory.measureReal_le_one
      linarith
    · simp [hΩ]
  have hsup_le : ∀ (Ω : Set Λ) (hΩ : MeasurableSet Ω),
      |μ.real Ω - ν.real Ω| ≤ tvSupDist μ ν := by
    intro Ω hΩ
    rw [htv]
    have hle_sub : ∀ (E : Set Λ) (hE : MeasurableSet E),
        μ.real E - ν.real E ≤ (⨆ (A : Set Λ) (_ : MeasurableSet A), μ A - ν A).toReal := by
      intro E hE
      by_cases hle : ν E ≤ μ E
      · have hne_top : (⨆ (A : Set Λ) (_ : MeasurableSet A), μ A - ν A) ≠ ∞ := by
          refine ne_top_of_le_ne_top ENNReal.one_ne_top (iSup₂_le fun A _ ↦ ?_)
          exact tsub_le_self.trans MeasureTheory.prob_le_one
        rw [measureReal_def, measureReal_def, ← ENNReal.toReal_sub_of_le hle (measure_ne_top _ _)]
        exact ENNReal.toReal_mono hne_top (le_iSup₂ (f := fun A _ ↦ μ A - ν A) E hE)
      · have hlt : μ.real E - ν.real E < 0 := by
          have := not_le.mp hle
          have hlt' : μ.real E < ν.real E := by
            rw [measureReal_def, measureReal_def]
            exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr this
          linarith
        exact le_trans hlt.le ENNReal.toReal_nonneg
    rcases le_or_gt (ν.real Ω) (μ.real Ω) with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hle_sub Ω hΩ
    · rw [abs_of_neg (sub_neg.mpr hgt), neg_sub]
      have hcompl : ν.real Ω - μ.real Ω = μ.real Ωᶜ - ν.real Ωᶜ := by
        rw [probReal_compl_eq_one_sub hΩ, probReal_compl_eq_one_sub hΩ]
        ring
      rw [hcompl]
      exact hle_sub Ωᶜ hΩ.compl
  apply le_antisymm
  · rw [htv]
    by_cases hpos : 0 < (⨆ (A : Set Λ) (_ : MeasurableSet A), μ A - ν A).toReal
    · refine ENNReal.toReal_le_of_le_ofReal
          (Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)
          (iSup₂_le fun Ω hΩ ↦ ?_)
      have h1 : μ Ω - ν Ω ≤ ENNReal.ofReal |μ.real Ω - ν.real Ω| := by
        by_cases hle : ν Ω ≤ μ Ω
        · rw [← ENNReal.ofReal_toReal (measure_ne_top μ Ω),
            ← ENNReal.ofReal_toReal (measure_ne_top ν Ω),
            ← measureReal_def, ← measureReal_def, ← ENNReal.ofReal_sub _ measureReal_nonneg]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
        · have hle' : μ Ω ≤ ν Ω := (not_le.mp hle).le
          rw [tsub_eq_zero_of_le hle']
          exact zero_le
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hci : |μ.real Ω - ν.real Ω| =
          ⨆ (_ : MeasurableSet Ω), |μ.real Ω - ν.real Ω| := by
        simp [hΩ]
      rw [hci]
      exact le_ciSup hbdd_outer Ω
    · have hz : (⨆ (A : Set Λ) (_ : MeasurableSet A), μ A - ν A).toReal = 0 :=
        le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
      rw [hz]
      exact Real.iSup_nonneg fun Ω ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _
  · refine ciSup_le fun Ω ↦ ?_
    by_cases hΩ : MeasurableSet Ω
    · simpa only [hΩ, ciSup_pos] using hsup_le Ω hΩ
    · have h0 : (⨆ (_ : MeasurableSet Ω), |μ.real Ω - ν.real Ω|) = 0 := by simp [hΩ]
      rw [h0]
      exact tvSupDist_nonneg μ ν

lemma tvSupDist_detCondMeasure_eq {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (D : DeterministicOntologicalModel O_S Λ) (μ : ProbabilityMeasure Λ) (A : O_S)
    (Δ : Set (Spectrum A.1)) (hpos : 0 < (μ : Measure Λ) (D.obsRV A ⁻¹' Δ)) :
    tvSupDist (detCondMeasure D (μ : Measure Λ) A Δ) (μ : Measure Λ) =
      1 - (μ : Measure Λ).real (D.obsRV A ⁻¹' Δ) := by
  rw [tvSupDist_def, detCondMeasure_def, Measure.tvDist_cond_self (μ : Measure Λ) hpos.ne']
  ring

lemma tvSupDist_detCondMeasure_le {O_S : Set (Observable H)} {Λ : Type*} [MeasurableSpace Λ]
    (D : DeterministicOntologicalModel O_S Λ) (μ : ProbabilityMeasure Λ) (A : O_S)
    (Δ : Set (Spectrum A.1)) (hpos : 0 < (μ : Measure Λ) (D.obsRV A ⁻¹' Δ))
    (ν : ProbabilityMeasure Λ) (hν : (ν : Measure Λ).real (D.obsRV A ⁻¹' Δ) = 1) :
    tvSupDist (detCondMeasure D (μ : Measure Λ) A Δ) (μ : Measure Λ) ≤
      tvSupDist (ν : Measure Λ) (μ : Measure Λ) := by
  rw [tvSupDist_detCondMeasure_eq D μ A Δ hpos, tvSupDist_def, tvDist]
  have heq : (ν : Measure Λ) Set.univ = (μ : Measure Λ) Set.univ := by simp
  rw [etvDist_eq_two_mul_iSup_sub heq]
  have hpre : MeasurableSet (D.obsRV A ⁻¹' Δ) :=
    D.measurable_obsRV A (MeasurableSet.of_discrete (s := Δ))
  have hν_enn : (ν : Measure Λ) (D.obsRV A ⁻¹' Δ) = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hν, ENNReal.ofReal_one]
  have hsub : 1 - (μ : Measure Λ) (D.obsRV A ⁻¹' Δ) ≤
      ⨆ (E : Set Λ) (_ : MeasurableSet E), (ν : Measure Λ) E - (μ : Measure Λ) E := by
    rw [← hν_enn]
    exact le_iSup₂ (f := fun E _ ↦ (ν : Measure Λ) E - (μ : Measure Λ) E)
      (D.obsRV A ⁻¹' Δ) hpre
  have hne_top :
      (⨆ (E : Set Λ) (_ : MeasurableSet E), (ν : Measure Λ) E - (μ : Measure Λ) E) ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top (iSup₂_le fun E _ ↦ ?_)
    exact tsub_le_self.trans MeasureTheory.prob_le_one
  have hr : 1 - (μ : Measure Λ).real (D.obsRV A ⁻¹' Δ) ≤
      (⨆ (E : Set Λ) (_ : MeasurableSet E), (ν : Measure Λ) E - (μ : Measure Λ) E).toReal := by
    rw [measureReal_def, ← ENNReal.toReal_one,
      ← ENNReal.toReal_sub_of_le MeasureTheory.prob_le_one ENNReal.one_ne_top]
    exact ENNReal.toReal_mono hne_top hsub
  rw [ENNReal.toReal_mul]
  norm_num at hr ⊢
  linarith

/-- Conditioning $\mu$ on $\Omega_\Delta = f_{\hat{A}}^{-1}(\Delta)$ minimizes the total variation
distance to $\mu$ among all probability measures assigning probability $1$ to
$[\hat{A} \in \Delta]$. -/
theorem tvSupDist_detCondMeasure_eq_iInf {O_S : Set (Observable H)} {Λ : Type*}
    [MeasurableSpace Λ] (D : DeterministicOntologicalModel O_S Λ) (μ : ProbabilityMeasure Λ)
    (A : O_S) (Δ : Set (Spectrum A.1)) (hpos : 0 < (μ : Measure Λ) (D.obsRV A ⁻¹' Δ)) :
    tvSupDist (detCondMeasure D (μ : Measure Λ) A Δ) (μ : Measure Λ) =
      ⨅ ν : {ν : ProbabilityMeasure Λ // (ν : Measure Λ).real (D.obsRV A ⁻¹' Δ) = 1},
        tvSupDist (ν.1 : Measure Λ) (μ : Measure Λ) := by
  have : IsProbabilityMeasure (detCondMeasure D (μ : Measure Λ) A Δ) :=
    cond_isProbabilityMeasure hpos.ne'
  have hν₀_real : (detCondMeasure D (μ : Measure Λ) A Δ).real (D.obsRV A ⁻¹' Δ) = 1 := by
    rw [detCondMeasure_def, measureReal_def,
      cond_apply_self hpos.ne' (measure_ne_top _ _), ENNReal.toReal_one]
  let ν₀ : {ν : ProbabilityMeasure Λ // (ν : Measure Λ).real (D.obsRV A ⁻¹' Δ) = 1} :=
    ⟨⟨detCondMeasure D (μ : Measure Λ) A Δ, this⟩, hν₀_real⟩
  have : Nonempty {ν : ProbabilityMeasure Λ // (ν : Measure Λ).real (D.obsRV A ⁻¹' Δ) = 1} :=
    ⟨ν₀⟩
  apply le_antisymm
  · exact le_ciInf fun ν ↦ tvSupDist_detCondMeasure_le D μ A Δ hpos ν.1 ν.2
  · have hbdd : BddBelow (Set.range fun ν :
        {ν : ProbabilityMeasure Λ // (ν : Measure Λ).real (D.obsRV A ⁻¹' Δ) = 1} ↦
        tvSupDist (ν.1 : Measure Λ) (μ : Measure Λ)) :=
      ⟨0, by rintro _ ⟨ν, rfl⟩; exact tvSupDist_nonneg _ _⟩
    exact ciInf_le hbdd ν₀

end Lemma4VariationDistance

end Papers.arxiv_2502_15615
