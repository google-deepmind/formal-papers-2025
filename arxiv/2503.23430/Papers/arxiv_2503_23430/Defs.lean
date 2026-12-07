module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngjun Song, Youngsik Hwang, Jonghun Lee,
   Heechang Lee, Dong-Young Lim, "DGSAM: Domain Generalization via Individual Sharpness-Aware
   Minimization", arXiv:2503.23430 (v2), https://arxiv.org/abs/2503.23430. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.Basic

/-!
# Domain Generalization and Sharpness-Aware Minimization Definitions

Core mathematical definitions from Song, Hwang, Lee, Lee, and Lim,
*DGSAM: Domain Generalization via Individual Sharpness-Aware Minimization*, `arXiv:2503.23430v2`:
total and individual source losses, global and individual zeroth-order sharpness, SAM objective,
divergence uncertainty balls, average worst-case domain risk, and bounded/Lipschitz loss
assumptions (`Assumption \ref{ass:ell}` and Eq. `\eqref{eq:rho-delta}`).

## Main declarations

* `Papers.arxiv_2503_23430.totalLoss`: uniform average loss `(1 / S) ∑ i, L i θ` across `S`
  source domains.
* `Papers.arxiv_2503_23430.indivSharpness`, `Papers.arxiv_2503_23430.avgIndivSharpness`,
  `Papers.arxiv_2503_23430.globalSharpness`: individual and global zeroth-order sharpness on
  closed parameter balls of radius `ρ`, and the SAM objective `samObjective`.
* `Papers.arxiv_2503_23430.expectedLoss`, `Papers.arxiv_2503_23430.uncertaintyBall`,
  `Papers.arxiv_2503_23430.domainWorstRisk`, `Papers.arxiv_2503_23430.worstCaseRisk`:
  population risk under a probability measure, `δ`-divergence balls, and average worst-case
  domain risk.
* `Papers.arxiv_2503_23430.LossBounds`, `Papers.arxiv_2503_23430.DataLipschitz`:
  uniform boundedness, parameter Lipschitzness, and data-space Lipschitzness assumptions.
* `Papers.arxiv_2503_23430.rhoKL`, `Papers.arxiv_2503_23430.rhoTV`,
  `Papers.arxiv_2503_23430.rhoW1`: perturbation radii from `\eqref{eq:rho-delta}` and
  corrected distribution-shift bounds.

## Source correspondence

Formalizes Sections 2, 3.1, 3.2, and Appendix B.2 (`eq:loss_source`, `eq:sam_objective`,
`ass:ell`, `eq:rho-delta`) of `arXiv:2503.23430v2`.

## Formalization Notes

None in the definitions themselves; the factor-of-2 discrepancy for `rhoKL` under signed
`|ℓ| ≤ M` and the logical gap between parameter sharpness and distribution shift are
formalized in `DistributionShift.lean` and `Errata.lean`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2503_23430

section TotalLoss

variable {E : Type*}

/-- Total source domain loss `(1 / S) ∑ i, L i θ` across `S` source domains
(Eq. `(1)` / `\label{eq:loss_source}`). -/
def totalLoss {S : ℕ} (L : Fin S → E → ℝ) (θ : E) : ℝ :=
  (S : ℝ)⁻¹ * ∑ i : Fin S, L i θ

/-- Defining equation for `totalLoss`. -/
theorem totalLoss_def {S : ℕ} (L : Fin S → E → ℝ) :
    totalLoss L = fun θ ↦ (S : ℝ)⁻¹ * ∑ i : Fin S, L i θ := by rfl

/-- Evaluation formula for `totalLoss`. -/
@[simp]
theorem totalLoss_apply {S : ℕ} (L : Fin S → E → ℝ) (θ : E) :
    totalLoss L θ = (S : ℝ)⁻¹ * ∑ i : Fin S, L i θ := by rfl

/-- For a collection of vanishing losses, `totalLoss` vanishes everywhere. -/
theorem totalLoss_zero {S : ℕ} (θ : E) :
    totalLoss (fun (_ : Fin S) (_ : E) ↦ (0 : ℝ)) θ = 0 := by
  simp [totalLoss]

end TotalLoss

section Sharpness

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Individual zeroth-order sharpness `sup_{‖ε‖ ≤ ρ} (f (θ + ε) - f θ)` of a loss `f`
at parameter `θ` and radius `ρ`. -/
def indivSharpness (f : E → ℝ) (ρ : ℝ) (θ : E) : ℝ :=
  sSup {r : ℝ | ∃ ε : E, ‖ε‖ ≤ ρ ∧ r = f (θ + ε) - f θ}

/-- Defining equation for `indivSharpness`. -/
theorem indivSharpness_def (f : E → ℝ) (ρ : ℝ) :
    indivSharpness f ρ = fun θ ↦ sSup {r : ℝ | ∃ ε : E, ‖ε‖ ≤ ρ ∧ r = f (θ + ε) - f θ} := by
  rfl

/-- Evaluation formula for `indivSharpness`. -/
@[simp]
theorem indivSharpness_apply (f : E → ℝ) (ρ : ℝ) (θ : E) :
    indivSharpness f ρ θ = sSup {r : ℝ | ∃ ε : E, ‖ε‖ ≤ ρ ∧ r = f (θ + ε) - f θ} := by rfl

/-- Average individual sharpness `(1 / S) ∑ i, S_i(θ; ρ)` across `S` domains. -/
def avgIndivSharpness {S : ℕ} (L : Fin S → E → ℝ) (ρ : ℝ) (θ : E) : ℝ :=
  (S : ℝ)⁻¹ * ∑ i : Fin S, indivSharpness (L i) ρ θ

/-- Defining equation for `avgIndivSharpness`. -/
theorem avgIndivSharpness_def {S : ℕ} (L : Fin S → E → ℝ) (ρ : ℝ) :
    avgIndivSharpness L ρ = fun θ ↦ (S : ℝ)⁻¹ * ∑ i : Fin S, indivSharpness (L i) ρ θ := by
  rfl

/-- Evaluation formula for `avgIndivSharpness`. -/
@[simp]
theorem avgIndivSharpness_apply {S : ℕ} (L : Fin S → E → ℝ) (ρ : ℝ) (θ : E) :
    avgIndivSharpness L ρ θ = (S : ℝ)⁻¹ * ∑ i : Fin S, indivSharpness (L i) ρ θ := by rfl

/-- Global zeroth-order sharpness `S_global(θ; ρ)` of the total source loss. -/
def globalSharpness {S : ℕ} (L : Fin S → E → ℝ) (ρ : ℝ) (θ : E) : ℝ :=
  indivSharpness (totalLoss L) ρ θ

/-- Defining equation for `globalSharpness`. -/
theorem globalSharpness_def {S : ℕ} (L : Fin S → E → ℝ) (ρ : ℝ) :
    globalSharpness L ρ = indivSharpness (totalLoss L) ρ := by rfl

/-- Evaluation formula for `globalSharpness`. -/
@[simp]
theorem globalSharpness_apply {S : ℕ} (L : Fin S → E → ℝ) (ρ : ℝ) (θ : E) :
    globalSharpness L ρ θ = indivSharpness (totalLoss L) ρ θ := by rfl

/-- Sharpness-Aware Minimization (SAM) objective `f θ + S_f(θ; ρ)`
(Eq. `\eqref{eq:sam_objective}`). -/
def samObjective (f : E → ℝ) (ρ : ℝ) (θ : E) : ℝ :=
  f θ + indivSharpness f ρ θ

/-- Defining equation for `samObjective`. -/
theorem samObjective_def (f : E → ℝ) (ρ : ℝ) :
    samObjective f ρ = fun θ ↦ f θ + indivSharpness f ρ θ := by rfl

/-- Evaluation formula for `samObjective`. -/
@[simp]
theorem samObjective_apply (f : E → ℝ) (ρ : ℝ) (θ : E) :
    samObjective f ρ θ = f θ + indivSharpness f ρ θ := by rfl

/-- The perturbation increment set defining `indivSharpness f ρ θ` is nonempty when `0 ≤ ρ`. -/
theorem sharpnessSet_nonempty (f : E → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : E) :
    {r : ℝ | ∃ ε : E, ‖ε‖ ≤ ρ ∧ r = f (θ + ε) - f θ}.Nonempty :=
  ⟨0, 0, by simpa using hρ, by simp⟩

/-- Individual sharpness is always nonnegative when `0 ≤ ρ`. -/
theorem indivSharpness_nonneg (f : E → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : E) :
    0 ≤ indivSharpness f ρ θ := by
  rw [indivSharpness_apply]
  by_cases hbdd : BddAbove {r : ℝ | ∃ ε : E, ‖ε‖ ≤ ρ ∧ r = f (θ + ε) - f θ}
  · exact le_csSup hbdd ⟨0, by simpa using hρ, by simp⟩
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Global sharpness is always nonnegative when `0 ≤ ρ`. -/
theorem globalSharpness_nonneg {S : ℕ} (L : Fin S → E → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : E) :
    0 ≤ globalSharpness L ρ θ :=
  indivSharpness_nonneg (totalLoss L) hρ θ

/-- Every perturbation `ε` with `‖ε‖ ≤ ρ` gives a lower bound on `indivSharpness f ρ θ`
when the perturbation set is bounded above. -/
theorem sub_le_indivSharpness {f : E → ℝ} {ρ : ℝ} {θ ε : E}
    (hbdd : BddAbove {r : ℝ | ∃ ε' : E, ‖ε'‖ ≤ ρ ∧ r = f (θ + ε') - f θ})
    (hε : ‖ε‖ ≤ ρ) :
    f (θ + ε) - f θ ≤ indivSharpness f ρ θ := by
  rw [indivSharpness_apply]
  exact le_csSup hbdd ⟨ε, hε, rfl⟩

/-- Upper bound on `indivSharpness f ρ θ` from a uniform perturbation bound `B` when `0 ≤ ρ`. -/
theorem indivSharpness_le_of_forall {f : E → ℝ} {ρ B : ℝ} (hρ : 0 ≤ ρ) (θ : E)
    (hB : ∀ ε : E, ‖ε‖ ≤ ρ → f (θ + ε) - f θ ≤ B) :
    indivSharpness f ρ θ ≤ B := by
  rw [indivSharpness_apply]
  refine csSup_le (sharpnessSet_nonempty f hρ θ) ?_
  rintro r ⟨ε, hε, rfl⟩
  exact hB ε hε

/-- Boundedness above of the sharpness perturbation set under a uniform local bound. -/
theorem bddAbove_sharpnessSet_of_forall {f : E → ℝ} {ρ B : ℝ} (θ : E)
    (hB : ∀ ε : E, ‖ε‖ ≤ ρ → f (θ + ε) - f θ ≤ B) :
    BddAbove {r : ℝ | ∃ ε : E, ‖ε‖ ≤ ρ ∧ r = f (θ + ε) - f θ} := by
  refine ⟨B, ?_⟩
  rintro r ⟨ε, hε, rfl⟩
  exact hB ε hε

/-- If `f` is locally `G`-Lipschitz around `θ` on radius `ρ`, its sharpness is at most `G * ρ`. -/
theorem indivSharpness_le_mul_of_lipschitz {f : E → ℝ} {ρ G : ℝ} (hρ : 0 ≤ ρ) (hG : 0 ≤ G)
    (θ : E) (hlip : ∀ ε : E, ‖ε‖ ≤ ρ → |f (θ + ε) - f θ| ≤ G * ‖ε‖) :
    indivSharpness f ρ θ ≤ G * ρ :=
  indivSharpness_le_of_forall hρ θ fun ε hε ↦
    (le_abs_self _).trans ((hlip ε hε).trans (mul_le_mul_of_nonneg_left hε hG))

/-- Global sharpness never exceeds average individual sharpness when each domain loss is bounded
above on the `ρ`-ball around `θ`. -/
theorem globalSharpness_le_avgIndivSharpness {S : ℕ} (hS : 0 < S) (L : Fin S → E → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : E)
    (hbdd : ∀ i : Fin S, BddAbove {r : ℝ | ∃ ε : E, ‖ε‖ ≤ ρ ∧ r = L i (θ + ε) - L i θ}) :
    globalSharpness L ρ θ ≤ avgIndivSharpness L ρ θ := by
  rw [globalSharpness_apply, avgIndivSharpness_apply]
  refine indivSharpness_le_of_forall hρ θ fun ε hε ↦ ?_
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [totalLoss_apply, totalLoss_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hSpos.le)
  exact Finset.sum_le_sum fun i _ ↦ sub_le_indivSharpness (hbdd i) hε

end Sharpness

section DistributionShift

variable {E X : Type*}

/-- Population risk `E_{x ~ D}[ℓ(θ, x)]` of model parameter `θ` under distribution `D`. -/
def expectedLoss [MeasurableSpace X] (ℓ : E → X → ℝ) (D : ProbabilityMeasure X) (θ : E) : ℝ :=
  ∫ x, ℓ θ x ∂(D : Measure X)

/-- Defining equation for `expectedLoss`. -/
theorem expectedLoss_def [MeasurableSpace X] (ℓ : E → X → ℝ) (D : ProbabilityMeasure X) :
    expectedLoss ℓ D = fun θ ↦ ∫ x, ℓ θ x ∂(D : Measure X) := by rfl

/-- Evaluation formula for `expectedLoss`. -/
@[simp]
theorem expectedLoss_apply [MeasurableSpace X] (ℓ : E → X → ℝ) (D : ProbabilityMeasure X) (θ : E) :
    expectedLoss ℓ D θ = ∫ x, ℓ θ x ∂(D : Measure X) := by rfl

/-- Divergence uncertainty ball `U(D₀, δ) = {D | div D D₀ ≤ ENNReal.ofReal δ}` on probability
measures. -/
def uncertaintyBall [MeasurableSpace X] (div : Measure X → Measure X → ℝ≥0∞)
    (D₀ : ProbabilityMeasure X) (δ : ℝ) : Set (ProbabilityMeasure X) :=
  {D : ProbabilityMeasure X | div (D : Measure X) (D₀ : Measure X) ≤ ENNReal.ofReal δ}

/-- Defining equation for `uncertaintyBall`. -/
theorem uncertaintyBall_def [MeasurableSpace X] (div : Measure X → Measure X → ℝ≥0∞)
    (D₀ : ProbabilityMeasure X) (δ : ℝ) :
    uncertaintyBall div D₀ δ =
      {D : ProbabilityMeasure X | div (D : Measure X) (D₀ : Measure X) ≤ ENNReal.ofReal δ} := by
  rfl

/-- Membership characterization for `uncertaintyBall`. -/
@[simp]
theorem mem_uncertaintyBall_iff [MeasurableSpace X] {div : Measure X → Measure X → ℝ≥0∞}
    {D₀ D : ProbabilityMeasure X} {δ : ℝ} :
    D ∈ uncertaintyBall div D₀ δ ↔ div (D : Measure X) (D₀ : Measure X) ≤ ENNReal.ofReal δ := by
  rw [uncertaintyBall_def]
  exact Iff.rfl

/-- Any reflexive divergence places `D₀` inside its own `δ`-uncertainty ball. -/
theorem self_mem_uncertaintyBall [MeasurableSpace X] {div : Measure X → Measure X → ℝ≥0∞}
    (D₀ : ProbabilityMeasure X) (δ : ℝ)
    (hself : div (D₀ : Measure X) (D₀ : Measure X) = 0) :
    D₀ ∈ uncertaintyBall div D₀ δ := by
  simp [hself]

/-- Monotonicity of `uncertaintyBall` in the divergence threshold `δ`. -/
theorem uncertaintyBall_mono [MeasurableSpace X] (div : Measure X → Measure X → ℝ≥0∞)
    (D₀ : ProbabilityMeasure X) {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    uncertaintyBall div D₀ δ₁ ⊆ uncertaintyBall div D₀ δ₂ := by
  intro D hD
  rw [mem_uncertaintyBall_iff] at hD ⊢
  exact le_trans hD (ENNReal.ofReal_le_ofReal hδ)

/-- Worst-case risk over the `δ`-divergence ball centered at source distribution `D₀`:
`sup_{D ∈ U(D₀, δ)} L_D(θ)`. -/
def domainWorstRisk [MeasurableSpace X] (div : Measure X → Measure X → ℝ≥0∞)
    (ℓ : E → X → ℝ) (D₀ : ProbabilityMeasure X) (δ : ℝ) (θ : E) : ℝ :=
  sSup {r : ℝ | ∃ D ∈ uncertaintyBall div D₀ δ, r = expectedLoss ℓ D θ}

/-- Defining equation for `domainWorstRisk`. -/
theorem domainWorstRisk_def [MeasurableSpace X] (div : Measure X → Measure X → ℝ≥0∞)
    (ℓ : E → X → ℝ) (D₀ : ProbabilityMeasure X) (δ : ℝ) :
    domainWorstRisk div ℓ D₀ δ =
      fun θ ↦ sSup {r : ℝ | ∃ D ∈ uncertaintyBall div D₀ δ, r = expectedLoss ℓ D θ} := by rfl

/-- Evaluation formula for `domainWorstRisk`. -/
@[simp]
theorem domainWorstRisk_apply [MeasurableSpace X] (div : Measure X → Measure X → ℝ≥0∞)
    (ℓ : E → X → ℝ) (D₀ : ProbabilityMeasure X) (δ : ℝ) (θ : E) :
    domainWorstRisk div ℓ D₀ δ θ =
      sSup {r : ℝ | ∃ D ∈ uncertaintyBall div D₀ δ, r = expectedLoss ℓ D θ} := by rfl

/-- Average worst-case domain risk `E(θ; δ) = (1 / S) ∑ i, sup_{D ∈ U_i^δ} L_D(θ)`
(Section 3.2 of `arXiv:2503.23430v2`). -/
def worstCaseRisk [MeasurableSpace X] {S : ℕ} (div : Measure X → Measure X → ℝ≥0∞)
    (ℓ : E → X → ℝ) (src : Fin S → ProbabilityMeasure X) (δ : ℝ) (θ : E) : ℝ :=
  (S : ℝ)⁻¹ * ∑ i : Fin S, domainWorstRisk div ℓ (src i) δ θ

/-- Defining equation for `worstCaseRisk`. -/
theorem worstCaseRisk_def [MeasurableSpace X] {S : ℕ} (div : Measure X → Measure X → ℝ≥0∞)
    (ℓ : E → X → ℝ) (src : Fin S → ProbabilityMeasure X) (δ : ℝ) :
    worstCaseRisk div ℓ src δ =
      fun θ ↦ (S : ℝ)⁻¹ * ∑ i : Fin S, domainWorstRisk div ℓ (src i) δ θ := by rfl

/-- Evaluation formula for `worstCaseRisk`. -/
@[simp]
theorem worstCaseRisk_apply [MeasurableSpace X] {S : ℕ} (div : Measure X → Measure X → ℝ≥0∞)
    (ℓ : E → X → ℝ) (src : Fin S → ProbabilityMeasure X) (δ : ℝ) (θ : E) :
    worstCaseRisk div ℓ src δ θ =
      (S : ℝ)⁻¹ * ∑ i : Fin S, domainWorstRisk div ℓ (src i) δ θ := by rfl

/-- Core boundedness and parameter-Lipschitz assumptions on the loss `ℓ(θ, x)`
(`Assumption \ref{ass:ell}`). -/
structure LossBounds [SeminormedAddCommGroup E] [MeasurableSpace X]
    (M G : ℝ) (ℓ : E → X → ℝ) : Prop where
  /-- Uniform bound `M` is nonnegative. -/
  nonneg_bound : 0 ≤ M
  /-- Parameter Lipschitz constant `G` is nonnegative. -/
  nonneg_paramLip : 0 ≤ G
  /-- For each `θ`, `x ↦ ℓ θ x` is measurable. -/
  measurable_loss : ∀ θ : E, Measurable (ℓ θ)
  /-- Uniform magnitude bound `|ℓ θ x| ≤ M`. -/
  abs_le : ∀ θ : E, ∀ x : X, |ℓ θ x| ≤ M
  /-- Parameter Lipschitz condition `|ℓ θ x - ℓ θ' x| ≤ G * ‖θ - θ'‖`. -/
  param_lipschitz : ∀ θ θ' : E, ∀ x : X, |ℓ θ x - ℓ θ' x| ≤ G * ‖θ - θ'‖

/-- Additional data-space Lipschitz hypothesis on `ℓ(θ, x)` required for `Div = W₁` in
`Assumption \ref{ass:ell}`. -/
structure DataLipschitz [PseudoEMetricSpace X] (Lx : ℝ) (ℓ : E → X → ℝ) : Prop where
  /-- Data Lipschitz constant `Lx` is nonnegative. -/
  nonneg_dataLip : 0 ≤ Lx
  /-- For each `θ`, `x ↦ ℓ θ x` is `Lx`-Lipschitz in `x` with respect to `edist`. -/
  edist_le : ∀ θ : E, ∀ x x' : X, ENNReal.ofReal |ℓ θ x - ℓ θ x'| ≤ ENNReal.ofReal Lx * edist x x'

/-- Perturbation radius `ρ(δ) = (M / G) * √(δ / 2)` for KL divergence from `\eqref{eq:rho-delta}`.
-/
def rhoKL (M G δ : ℝ) : ℝ := (M / G) * Real.sqrt (δ / 2)

/-- Defining equation for `rhoKL`. -/
@[simp]
theorem rhoKL_def (M G δ : ℝ) : rhoKL M G δ = (M / G) * Real.sqrt (δ / 2) := by rfl

/-- Perturbation radius `ρ(δ) = (M / G) * δ` for total variation from `\eqref{eq:rho-delta}`. -/
def rhoTV (M G δ : ℝ) : ℝ := (M / G) * δ

/-- Defining equation for `rhoTV`. -/
@[simp]
theorem rhoTV_def (M G δ : ℝ) : rhoTV M G δ = (M / G) * δ := by rfl

/-- Perturbation radius `ρ(δ) = (L_x / G) * δ` for Wasserstein-1 distance from
`\eqref{eq:rho-delta}`. -/
def rhoW1 (Lx G δ : ℝ) : ℝ := (Lx / G) * δ

/-- Defining equation for `rhoW1`. -/
@[simp]
theorem rhoW1_def (Lx G δ : ℝ) : rhoW1 Lx G δ = (Lx / G) * δ := by rfl

/-- Sharp KL risk-shift bound `M * √(2 * δ)` for signed losses satisfying `|ℓ| ≤ M`. -/
def klShiftBound (M δ : ℝ) : ℝ := M * Real.sqrt (2 * δ)

/-- Defining equation for `klShiftBound`. -/
@[simp]
theorem klShiftBound_def (M δ : ℝ) : klShiftBound M δ = M * Real.sqrt (2 * δ) := by rfl

/-- KL risk-shift bound `M * √(δ / 2)` for nonnegative losses `0 ≤ ℓ ≤ M`. -/
def klNonnegShiftBound (M δ : ℝ) : ℝ := M * Real.sqrt (δ / 2)

/-- Defining equation for `klNonnegShiftBound`. -/
@[simp]
theorem klNonnegShiftBound_def (M δ : ℝ) :
    klNonnegShiftBound M δ = M * Real.sqrt (δ / 2) := by rfl

/-- Under `LossBounds M G ℓ`, `x ↦ ℓ θ x` is integrable against any probability measure. -/
theorem LossBounds.integrable [SeminormedAddCommGroup E] [MeasurableSpace X]
    {M G : ℝ} {ℓ : E → X → ℝ} (hℓ : LossBounds M G ℓ) (D : ProbabilityMeasure X) (θ : E) :
    Integrable (ℓ θ) (D : Measure X) :=
  Integrable.of_bound (hℓ.measurable_loss θ).aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hℓ.abs_le θ x)

/-- Under `LossBounds M G ℓ`, the risk uncertainty set `{L_D(θ) | D ∈ U(D₀, δ)}` is bounded above
by `M`. -/
theorem LossBounds.bddAbove_domainWorstRiskSet [SeminormedAddCommGroup E] [MeasurableSpace X]
    {M G : ℝ} {ℓ : E → X → ℝ} (hℓ : LossBounds M G ℓ)
    (div : Measure X → Measure X → ℝ≥0∞) (D₀ : ProbabilityMeasure X) (δ : ℝ) (θ : E) :
    BddAbove {r : ℝ | ∃ D ∈ uncertaintyBall div D₀ δ, r = expectedLoss ℓ D θ} := by
  refine ⟨M, ?_⟩
  rintro r ⟨D, _, rfl⟩
  rw [expectedLoss_apply]
  refine (le_abs_self _).trans ?_
  calc
    |∫ x, ℓ θ x ∂(D : Measure X)| ≤ ∫ x, |ℓ θ x| ∂(D : Measure X) :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _ : X, M ∂(D : Measure X) :=
      integral_mono ((hℓ.integrable D θ).abs) (integrable_const M) fun x ↦ hℓ.abs_le θ x
    _ = M := by simp

end DistributionShift

end Papers.arxiv_2503_23430
