module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lóránt Nagy, Miklós Rásonyi, "On the
   utility problem in a market where price impact is transient", arXiv:2511.12093 (v2),
   https://arxiv.org/abs/2511.12093v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12093.MarketModel
public import PaperLib.MeasureTheory.Function.ContinuousCondExp

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Single-Step Value Function Assumptions and Conditional Expectation Regularity

Formalizes Section 4 Assumptions `\ref{A1}`–`\ref{A3}` and Lemmas
`\ref{continuous_version}`, `\ref{lemma::infinite_loss}`, and `\ref{lemma::monotonicity_}` of
Lóránt Nagy and Miklós Rásonyi, *"On the utility problem in a market where price impact is
transient"* (`arXiv:2511.12093v2`).

## Main declarations

* `Papers.arxiv_2511_12093.singleStepPayoff`: single-step continuation payoff
  $V(\omega, x, j, h) = G_0(\omega, x + \kappa_{d+1}(\omega, (j, h)), (j, h))$ at time step
  $t = d + 1$, where $j \in \mathbb{R}^d$ encodes past increments $(h_1, \ldots, h_d)$ and
  $h \in \mathbb{R}$ encodes the current trading increment $h_{d+1}$.
* `Papers.arxiv_2511_12093.HasStepRegularity`,
  `Papers.arxiv_2511_12093.HasStepUpperEnvelope`,
  `Papers.arxiv_2511_12093.HasStepLowerBound`: regularity, upper envelope, and uniform local
  integrable lower bound assumptions (`\ref{A1}`, `\ref{A2}`, `\ref{A3}`).
* `Papers.arxiv_2511_12093.IsCondExpVersion`,
  `Papers.arxiv_2511_12093.exists_continuous_condExpVersion`: existence of a jointly
  $(\mathcal{H} \otimes \mathcal{B}(\mathbb{R}^{d+2}))$-measurable, everywhere path-continuous
  version $L(\omega, x, j, h)$ of $E[V(x, j, h) \mid \mathcal{H}]$ bounded above by $C$
  (`Lemma \ref{continuous_version}`).
* `Papers.arxiv_2511_12093.condExp_indicator_singleStepPayoff_ae_eq`,
  `Papers.arxiv_2511_12093.condExp_singleStepPayoff_ae_eq_of_bdd`,
  `Papers.arxiv_2511_12093.condExp_singleStepPayoff_ae_eq_of_integrable`,
  `Papers.arxiv_2511_12093.integrable_singleStepPayoff_comp_iff`,
  `Papers.arxiv_2511_12093.expectedUtility_singleStepPayoff_comp_eq`: substitution of
  $\mathcal{H}$-measurable random arguments $(X, J, H)$ into $L$ and $V$ (`\eqref{berak}`).
* `Papers.arxiv_2511_12093.condExpVersion_mono`: simultaneous almost-sure monotonicity of
  $L(\omega, \cdot, j, h)$ (`Lemma \ref{lemma::monotonicity_}`).
* `Papers.arxiv_2511_12093.exists_bound_condExpVersion_le`,
  `Papers.arxiv_2511_12093.condExpVersion_tendsto_atBot_iSup`,
  `Papers.arxiv_2511_12093.condExpVersion_tendsto_atBot_of_zero`: uniform ruin at large trade
  sizes $\sup_{j \in \mathbb{R}^d} L(\omega, x, j, h) \to -\infty$ as $|h| \to \infty$
  (`Lemma \ref{lemma::infinite_loss}`).

## Source correspondence

Corresponds to `impfin.tex` (`arXiv:2511.12093v2`), Section 4
(`\label{single}`, lines 587–763):
* Lines 590–594: `singleStepPayoff`.
* `Assumption \ref{A1}`: `HasStepRegularity`.
* `Assumption \ref{A2}`: `HasStepUpperEnvelope`.
* `Assumption \ref{A3}`: `HasStepLowerBound`.
* `Lemma \ref{continuous_version}` and `\eqref{berak}`: `IsCondExpVersion`,
  `exists_continuous_condExpVersion`, `condExp_indicator_singleStepPayoff_ae_eq`,
  `condExp_singleStepPayoff_ae_eq_of_bdd`, `condExp_singleStepPayoff_ae_eq_of_integrable`,
  `integrable_singleStepPayoff_comp_iff`, `expectedUtility_singleStepPayoff_comp_eq`.
* `Lemma \ref{lemma::infinite_loss}`: `exists_bound_condExpVersion_le`,
  `condExpVersion_tendsto_atBot_iSup`, `condExpVersion_tendsto_atBot_of_zero`.
* `Lemma \ref{lemma::monotonicity_}`: `condExpVersion_mono`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_12093

open Bornology Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Single-Step Continuation Payoff and Section 4 Assumptions -/

section PayoffAndAssumptions

variable {Ω : Type*}

/-- Single-step continuation payoff $V(\omega, x, j, h) =
G_0(\omega, x + \kappa_{d+1}(\omega, (j, h)), (j, h))$ at trading step $t = d + 1$, where
$j \in \mathbb{R}^d$ encodes past increments and $h \in \mathbb{R}$ is the current action. -/
@[expose] noncomputable def singleStepPayoff {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) (d : ℕ)
    (G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ) (ω : Ω) (x : ℝ) (j : Fin d → ℝ) (h : ℝ) : ℝ :=
  G₀ ω (x + innovation M d ω (Fin.snoc (α := fun _ ↦ ℝ) j h)) (Fin.snoc (α := fun _ ↦ ℝ) j h)

/-- Definitional unfolding of `singleStepPayoff`. -/
theorem singleStepPayoff_def {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (M : TransientMarket P ℱ) (d : ℕ) (G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ) :
    singleStepPayoff M d G₀ =
      fun ω x j h ↦
        G₀ ω (x + innovation M d ω (Fin.snoc (α := fun _ ↦ ℝ) j h))
          (Fin.snoc (α := fun _ ↦ ℝ) j h) :=
  rfl

/-- Pointwise evaluation of `singleStepPayoff`. -/
@[simp]
theorem singleStepPayoff_apply {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (M : TransientMarket P ℱ) (d : ℕ) (G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ)
    (ω : Ω) (x : ℝ) (j : Fin d → ℝ) (h : ℝ) :
    singleStepPayoff M d G₀ ω x j h =
      G₀ ω (x + innovation M d ω (Fin.snoc (α := fun _ ↦ ℝ) j h))
        (Fin.snoc (α := fun _ ↦ ℝ) j h) :=
  rfl

/-- Zero action `h = 0` incurs zero innovation in `singleStepPayoff`. -/
theorem singleStepPayoff_snoc_zero {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (M : TransientMarket P ℱ) (d : ℕ) (G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ)
    (ω : Ω) (x : ℝ) (j : Fin d → ℝ) :
    singleStepPayoff M d G₀ ω x j 0 = G₀ ω x (Fin.snoc (α := fun _ ↦ ℝ) j 0) := by
  simp [singleStepPayoff_apply]

/-- `Assumption \ref{A1}`: `G₀` is jointly measurable with respect to
`𝒢 ⊗ ℬ(ℝ × (Fin (d + 1) → ℝ))` and, `P`-almost surely, jointly continuous in `(x, v)` and
monotone in the wealth argument `x`. -/
def HasStepRegularity {mΩ : MeasurableSpace Ω} (P : Measure Ω) (d : ℕ) (𝒢 : MeasurableSpace Ω)
    (G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ) : Prop :=
  (@Measurable (Ω × ℝ × (Fin (d + 1) → ℝ)) ℝ (𝒢.prod inferInstance) _
      (fun p ↦ G₀ p.1 p.2.1 p.2.2)) ∧
    ∀ᵐ ω ∂P, Continuous (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ G₀ ω p.1 p.2) ∧
      ∀ v : Fin (d + 1) → ℝ, Monotone (fun x : ℝ ↦ G₀ ω x v)

/-- Unfolding characterization of `HasStepRegularity`. -/
theorem hasStepRegularity_iff {mΩ : MeasurableSpace Ω} (P : Measure Ω) (d : ℕ)
    (𝒢 : MeasurableSpace Ω) (G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ) :
    HasStepRegularity P d 𝒢 G₀ ↔
      (@Measurable (Ω × ℝ × (Fin (d + 1) → ℝ)) ℝ (𝒢.prod inferInstance) _
          (fun p ↦ G₀ p.1 p.2.1 p.2.2)) ∧
        ∀ᵐ ω ∂P, Continuous (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ G₀ ω p.1 p.2) ∧
          ∀ v : Fin (d + 1) → ℝ, Monotone (fun x : ℝ ↦ G₀ ω x v) :=
  Iff.rfl

/-- Joint measurability extracted from `HasStepRegularity`. -/
theorem HasStepRegularity.measurable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {𝒢 : MeasurableSpace Ω} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) :
    @Measurable (Ω × ℝ × (Fin (d + 1) → ℝ)) ℝ (𝒢.prod inferInstance) _
      (fun p ↦ G₀ p.1 p.2.1 p.2.2) :=
  hA1.1

/-- Almost-sure joint continuity extracted from `HasStepRegularity`. -/
theorem HasStepRegularity.ae_continuous {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {𝒢 : MeasurableSpace Ω} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) :
    ∀ᵐ ω ∂P, Continuous (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ G₀ ω p.1 p.2) :=
  hA1.2.mono fun _ hω ↦ hω.1

/-- Almost-sure monotonicity in wealth extracted from `HasStepRegularity`. -/
theorem HasStepRegularity.ae_monotone {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {𝒢 : MeasurableSpace Ω} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) :
    ∀ᵐ ω ∂P, ∀ v : Fin (d + 1) → ℝ, Monotone (fun x : ℝ ↦ G₀ ω x v) :=
  hA1.2.mono fun _ hω ↦ hω.2

/-- Ambient measurability of `fun ω ↦ singleStepPayoff M d G₀ ω x j h` at fixed `(x, j, h)`. -/
theorem HasStepRegularity.measurable_singleStepPayoff {𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) {d : ℕ}
    (hd : d < M.T) (h𝒢m : 𝒢 ≤ mΩ) {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (x : ℝ) (j : Fin d → ℝ) (h : ℝ) :
    Measurable (fun ω ↦ singleStepPayoff M d G₀ ω x j h) := by
  have hG₀_amb : Measurable (fun p : Ω × ℝ × (Fin (d + 1) → ℝ) ↦ G₀ p.1 p.2.1 p.2.2) :=
    hA1.measurable.mono (MeasurableSpace.prod_mono h𝒢m le_rfl) le_rfl
  let v : Fin (d + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) j h
  have h_arg : Measurable (fun ω : Ω ↦ (ω, (x + innovation M d ω v, v))) :=
    measurable_id.prodMk
      ((measurable_const.add (measurable_innovation_ambient M hd v)).prodMk measurable_const)
  exact hG₀_amb.comp h_arg

/-- Almost-sure joint continuity of `singleStepPayoff M d G₀ ω` in `(x, j, h)`. -/
theorem HasStepRegularity.ae_continuous_singleStepPayoff {𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) {d : ℕ}
    {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} (hA1 : HasStepRegularity P d 𝒢 G₀) :
    ∀ᵐ ω ∂P, Continuous
      (fun p : ℝ × (Fin d → ℝ) × ℝ ↦ singleStepPayoff M d G₀ ω p.1 p.2.1 p.2.2) := by
  filter_upwards [hA1.ae_continuous] with ω hω
  have h_snoc : Continuous (fun q : (Fin d → ℝ) × ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) q.1 q.2) := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp only [Fin.snoc_last]
      exact continuous_snd
    · simp only [Fin.snoc_castSucc]
      exact (continuous_apply k).comp continuous_fst
  have h_v : Continuous (fun p : ℝ × (Fin d → ℝ) × ℝ ↦
      Fin.snoc (α := fun _ ↦ ℝ) p.2.1 p.2.2) :=
    h_snoc.comp continuous_snd
  exact hω.comp ((continuous_fst.add ((continuous_innovation M d ω).comp h_v)).prodMk h_v)

/-- Almost-sure monotonicity of `singleStepPayoff M d G₀ ω · j h` in the wealth variable `x`. -/
theorem HasStepRegularity.ae_monotone_singleStepPayoff {𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) {d : ℕ}
    {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} (hA1 : HasStepRegularity P d 𝒢 G₀) :
    ∀ᵐ ω ∂P, ∀ (j : Fin d → ℝ) (h : ℝ), Monotone (fun x : ℝ ↦ singleStepPayoff M d G₀ ω x j h) := by
  filter_upwards [hA1.ae_monotone] with ω hω j h x₁ x₂ hx
  exact hω (Fin.snoc (α := fun _ ↦ ℝ) j h) (add_le_add_left hx _)

/-- `Assumption \ref{A2}`: there exist `C > 0` and a jointly measurable upper envelope
`Gbar₀ : Ω → ℝ → ℝ` that `P`-almost surely satisfies `Gbar₀ ω x → -∞` as `x → -∞`, is
continuous and nondecreasing in `x`, and bounds `G₀ ω x v ≤ Gbar₀ ω x ≤ C`. -/
def HasStepUpperEnvelope {mΩ : MeasurableSpace Ω} (P : Measure Ω) (d : ℕ) (C : ℝ)
    (G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ) (Gbar₀ : Ω → ℝ → ℝ) : Prop :=
  0 < C ∧ Measurable (Function.uncurry Gbar₀) ∧
    ∀ᵐ ω ∂P, Tendsto (Gbar₀ ω) atBot atBot ∧ Continuous (Gbar₀ ω) ∧ Monotone (Gbar₀ ω) ∧
      (∀ (x : ℝ) (v : Fin (d + 1) → ℝ), G₀ ω x v ≤ Gbar₀ ω x) ∧ (∀ x : ℝ, Gbar₀ ω x ≤ C)

/-- Unfolding characterization of `HasStepUpperEnvelope`. -/
theorem hasStepUpperEnvelope_iff {mΩ : MeasurableSpace Ω} (P : Measure Ω) (d : ℕ) (C : ℝ)
    (G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ) (Gbar₀ : Ω → ℝ → ℝ) :
    HasStepUpperEnvelope P d C G₀ Gbar₀ ↔
      0 < C ∧ Measurable (Function.uncurry Gbar₀) ∧
        ∀ᵐ ω ∂P, Tendsto (Gbar₀ ω) atBot atBot ∧ Continuous (Gbar₀ ω) ∧ Monotone (Gbar₀ ω) ∧
          (∀ (x : ℝ) (v : Fin (d + 1) → ℝ), G₀ ω x v ≤ Gbar₀ ω x) ∧ (∀ x : ℝ, Gbar₀ ω x ≤ C) :=
  Iff.rfl

/-- Positivity of the uniform upper bound `C` in `HasStepUpperEnvelope`. -/
theorem HasStepUpperEnvelope.C_pos {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {C : ℝ}
    {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀) : 0 < C :=
  hA2.1

/-- Joint measurability of `Gbar₀` extracted from `HasStepUpperEnvelope`. -/
theorem HasStepUpperEnvelope.measurable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ} {C : ℝ}
    {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀) :
    Measurable (Function.uncurry Gbar₀) :=
  hA2.2.1

/-- Almost-sure convergence `Gbar₀ ω x → -∞` as `x → -∞`. -/
theorem HasStepUpperEnvelope.ae_tendsto_atBot {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀) :
    ∀ᵐ ω ∂P, Tendsto (Gbar₀ ω) atBot atBot :=
  hA2.2.2.mono fun _ hω ↦ hω.1

/-- Almost-sure continuity of `Gbar₀ ω`. -/
theorem HasStepUpperEnvelope.ae_continuous {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀) :
    ∀ᵐ ω ∂P, Continuous (Gbar₀ ω) :=
  hA2.2.2.mono fun _ hω ↦ hω.2.1

/-- Almost-sure monotonicity of `Gbar₀ ω`. -/
theorem HasStepUpperEnvelope.ae_monotone {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀) :
    ∀ᵐ ω ∂P, Monotone (Gbar₀ ω) :=
  hA2.2.2.mono fun _ hω ↦ hω.2.2.1

/-- Almost-sure domination `G₀ ω x v ≤ Gbar₀ ω x`. -/
theorem HasStepUpperEnvelope.ae_le_envelope {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀) :
    ∀ᵐ ω ∂P, ∀ (x : ℝ) (v : Fin (d + 1) → ℝ), G₀ ω x v ≤ Gbar₀ ω x :=
  hA2.2.2.mono fun _ hω ↦ hω.2.2.2.1

/-- Almost-sure global upper bound `Gbar₀ ω x ≤ C`. -/
theorem HasStepUpperEnvelope.ae_envelope_le {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀) :
    ∀ᵐ ω ∂P, ∀ x : ℝ, Gbar₀ ω x ≤ C :=
  hA2.2.2.mono fun _ hω ↦ hω.2.2.2.2

/-- Almost-sure global upper bound `G₀ ω x v ≤ C`. -/
theorem HasStepUpperEnvelope.ae_le_const {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀) :
    ∀ᵐ ω ∂P, ∀ (x : ℝ) (v : Fin (d + 1) → ℝ), G₀ ω x v ≤ C :=
  hA2.2.2.mono fun _ hω x v ↦ (hω.2.2.2.1 x v).trans (hω.2.2.2.2 x)

/-- Almost-sure global upper bound `singleStepPayoff M d G₀ ω x j h ≤ C`. -/
theorem HasStepUpperEnvelope.ae_singleStepPayoff_le_const {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) {d : ℕ}
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀) :
    ∀ᵐ ω ∂P, ∀ (x : ℝ) (j : Fin d → ℝ) (h : ℝ), singleStepPayoff M d G₀ ω x j h ≤ C := by
  filter_upwards [hA2.ae_le_const] with ω hω x j h
  exact hω _ _

/-- `Assumption \ref{A3}`: for every `m : ℕ` there exists a `P`-integrable `𝒢`-measurable
random variable `L_m : Ω → ℝ` such that `P`-almost surely, for all `x ∈ [-m, m]`,
`v ∈ [-m, m]^{d+1}`, and `0 ≤ s ≤ d` (`1 ≤ t★ ≤ d + 1`),
`L_m ω ≤ G₀ ω (x + κ_{s+1}(ω, (v_1, ..., v_{s+1}))) v`. -/
def HasStepLowerBound {mΩ : MeasurableSpace Ω} (P : Measure Ω) {ℱ : Filtration ℕ mΩ}
    (M : TransientMarket P ℱ) (d : ℕ) (𝒢 : MeasurableSpace Ω)
    (G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ) : Prop :=
  ∀ m : ℕ, ∃ L_m : Ω → ℝ, Integrable L_m P ∧ Measurable[𝒢] L_m ∧
    ∀ᵐ ω ∂P, ∀ x : ℝ, |x| ≤ (m : ℝ) → ∀ v : Fin (d + 1) → ℝ, (∀ i, |v i| ≤ (m : ℝ)) →
      ∀ (s : ℕ) (hs : s ≤ d),
        L_m ω ≤ G₀ ω (x + innovation M s ω (fun i : Fin (s + 1) ↦ v ⟨i.1, by omega⟩)) v

/-- Unfolding characterization of `HasStepLowerBound`. -/
theorem hasStepLowerBound_iff {mΩ : MeasurableSpace Ω} (P : Measure Ω) {ℱ : Filtration ℕ mΩ}
    (M : TransientMarket P ℱ) (d : ℕ) (𝒢 : MeasurableSpace Ω)
    (G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ) :
    HasStepLowerBound P M d 𝒢 G₀ ↔
      ∀ m : ℕ, ∃ L_m : Ω → ℝ, Integrable L_m P ∧ Measurable[𝒢] L_m ∧
        ∀ᵐ ω ∂P, ∀ x : ℝ, |x| ≤ (m : ℝ) → ∀ v : Fin (d + 1) → ℝ, (∀ i, |v i| ≤ (m : ℝ)) →
          ∀ (s : ℕ) (hs : s ≤ d),
            L_m ω ≤ G₀ ω (x + innovation M s ω (fun i : Fin (s + 1) ↦ v ⟨i.1, by omega⟩)) v :=
  Iff.rfl

/-- Uniform integrable lower bound for `singleStepPayoff M d G₀ ω x j h` on cubes `[-m, m]^{d+2}`
extracted from `HasStepLowerBound` at `s = d`. -/
theorem HasStepLowerBound.exists_singleStepPayoff_bound {𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {M : TransientMarket P ℱ} {d : ℕ}
    {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} (hA3 : HasStepLowerBound P M d 𝒢 G₀) (m : ℕ) :
    ∃ L_m : Ω → ℝ, Integrable L_m P ∧ Measurable[𝒢] L_m ∧
      ∀ᵐ ω ∂P, ∀ x : ℝ, |x| ≤ (m : ℝ) → ∀ j : Fin d → ℝ, (∀ i, |j i| ≤ (m : ℝ)) →
        ∀ h : ℝ, |h| ≤ (m : ℝ) → L_m ω ≤ singleStepPayoff M d G₀ ω x j h := by
  obtain ⟨L_m, hL_int, hL_meas, hL_ae⟩ := hA3 m
  refine ⟨L_m, hL_int, hL_meas, ?_⟩
  filter_upwards [hL_ae] with ω hω x hx j hj h hh
  let v : Fin (d + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) j h
  have hv : ∀ i : Fin (d + 1), |v i| ≤ (m : ℝ) := by
    intro i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simpa only [v, Fin.snoc_last] using hh
    · simpa only [v, Fin.snoc_castSucc] using hj k
  have h_sub := hω x hx v hv d le_rfl
  have h_id : (fun i : Fin (d + 1) ↦ v ⟨i.1, by omega⟩) = v := by
    ext i
    rfl
  simpa only [singleStepPayoff_apply, v, h_id] using h_sub

/-- Pointwise `P`-integrability of `fun ω ↦ singleStepPayoff M d G₀ ω x j h` for every fixed
`(x, j, h)` under `HasStepRegularity`, `HasStepUpperEnvelope`, and `HasStepLowerBound`. -/
theorem singleStepPayoff_integrable_of_assumptions {𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {M : TransientMarket P ℱ}
    {d : ℕ} (hd : d < M.T) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀) (x : ℝ) (j : Fin d → ℝ) (h : ℝ) :
    Integrable (fun ω ↦ singleStepPayoff M d G₀ ω x j h) P := by
  obtain ⟨m, hm⟩ := exists_nat_ge (max (max |x| |h|) (∑ i : Fin d, |j i|))
  obtain ⟨L_m, hL_int, _, hL_ae⟩ := hA3.exists_singleStepPayoff_bound m
  have hx : |x| ≤ (m : ℝ) := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hh : |h| ≤ (m : ℝ) := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hj : ∀ i : Fin d, |j i| ≤ (m : ℝ) := fun i ↦
    (Finset.single_le_sum (fun k _ ↦ abs_nonneg (j k)) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans hm)
  refine integrable_of_le_of_le
    (hA1.measurable_singleStepPayoff M hd h𝒢m x j h).aestronglyMeasurable
    (hL_ae.mono fun ω hω ↦ hω x hx j hj h hh)
    (hA2.ae_singleStepPayoff_le_const M |>.mono fun ω hω ↦ hω x j h)
    hL_int (integrable_const C)

end PayoffAndAssumptions

/-! ### 2. Continuous Version of Conditional Expectation (`Lemma \ref{continuous_version}`) -/

section ContinuousVersion

variable {Ω : Type*}

private def packStep {d : ℕ} (x : ℝ) (j : Fin d → ℝ) (h : ℝ) : Fin (d + 2) → ℝ :=
  Fin.cons (α := fun _ ↦ ℝ) x (Fin.snoc (α := fun _ ↦ ℝ) j h)

private def unpackX {d : ℕ} (z : Fin (d + 2) → ℝ) : ℝ := z 0

private def unpackJ {d : ℕ} (z : Fin (d + 2) → ℝ) : Fin d → ℝ := fun i ↦ z i.succ.castSucc

private def unpackH {d : ℕ} (z : Fin (d + 2) → ℝ) : ℝ := z (Fin.last (d + 1))

private lemma unpackX_packStep {d : ℕ} (x : ℝ) (j : Fin d → ℝ) (h : ℝ) :
    unpackX (packStep x j h) = x :=
  rfl

private lemma unpackJ_packStep {d : ℕ} (x : ℝ) (j : Fin d → ℝ) (h : ℝ) :
    unpackJ (packStep x j h) = j := by
  ext i
  simp [unpackJ, packStep]

private lemma unpackH_packStep {d : ℕ} (x : ℝ) (j : Fin d → ℝ) (h : ℝ) :
    unpackH (packStep x j h) = h := by
  have h_last : Fin.last (d + 1) = (Fin.last d).succ := rfl
  rw [unpackH, packStep, h_last, Fin.cons_succ, Fin.snoc_last]

private lemma packStep_unpack {d : ℕ} (z : Fin (d + 2) → ℝ) :
    packStep (unpackX z) (unpackJ z) (unpackH z) = z := by
  ext i
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · rfl
  · refine Fin.lastCases ?_ (fun r ↦ ?_) k
    · have h_last : Fin.last (d + 1) = (Fin.last d).succ := rfl
      rw [packStep, unpackH, h_last, Fin.cons_succ, Fin.snoc_last]
    · simp [packStep, unpackJ]

private lemma continuous_packStep {d : ℕ} :
    Continuous (fun p : ℝ × (Fin d → ℝ) × ℝ ↦ packStep p.1 p.2.1 p.2.2) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · exact continuous_fst
  · refine Fin.lastCases ?_ (fun r ↦ ?_) k
    · simp only [packStep, Fin.cons_succ, Fin.snoc_last]
      exact continuous_snd.comp continuous_snd
    · simp only [packStep, Fin.cons_succ, Fin.snoc_castSucc]
      exact (continuous_apply r).comp (continuous_fst.comp continuous_snd)

private lemma continuous_unpack {d : ℕ} :
    Continuous (fun z : Fin (d + 2) → ℝ ↦ (unpackX z, (unpackJ z, unpackH z))) :=
  (continuous_apply 0).prodMk
    ((continuous_pi fun i ↦ continuous_apply i.succ.castSucc).prodMk
      (continuous_apply (Fin.last (d + 1))))

private lemma measurable_unpack_X {d : ℕ} {m : MeasurableSpace Ω}
    {Z : Ω → Fin (d + 2) → ℝ} (hZ : Measurable[m] Z) :
    Measurable[m] (fun ω ↦ unpackX (Z ω)) :=
  (continuous_apply 0).measurable.comp hZ

private lemma measurable_unpack_J {d : ℕ} {m : MeasurableSpace Ω}
    {Z : Ω → Fin (d + 2) → ℝ} (hZ : Measurable[m] Z) :
    Measurable[m] (fun ω ↦ unpackJ (Z ω)) :=
  Measurable.of_eval fun i ↦ (continuous_apply i.succ.castSucc).measurable.comp hZ

private lemma measurable_unpack_H {d : ℕ} {m : MeasurableSpace Ω}
    {Z : Ω → Fin (d + 2) → ℝ} (hZ : Measurable[m] Z) :
    Measurable[m] (fun ω ↦ unpackH (Z ω)) :=
  (continuous_apply (Fin.last (d + 1))).measurable.comp hZ

private lemma packStep_abs_le_iff {d : ℕ} (x : ℝ) (j : Fin d → ℝ) (h B : ℝ) :
    (∀ i : Fin (d + 2), |packStep x j h i| ≤ B) ↔
      |x| ≤ B ∧ (∀ i : Fin d, |j i| ≤ B) ∧ |h| ≤ B := by
  constructor
  · intro hz
    refine ⟨hz 0, fun i ↦ ?_, ?_⟩
    · simpa [packStep] using hz i.succ.castSucc
    · have h_last := hz (Fin.last (d + 1))
      have h_eq : Fin.last (d + 1) = (Fin.last d).succ := rfl
      rwa [packStep, h_eq, Fin.cons_succ, Fin.snoc_last] at h_last
  · rintro ⟨hx, hj, hh⟩ i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · exact hx
    · refine Fin.lastCases ?_ (fun r ↦ ?_) k
      · simpa [packStep] using hh
      · simpa [packStep] using hj r

private def stepCube {d : ℕ} (X : Ω → ℝ) (J : Ω → Fin d → ℝ) (H : Ω → ℝ) (m : ℕ) : Set Ω :=
  {ω : Ω | |X ω| ≤ (m : ℝ) ∧ (∀ i : Fin d, |J ω i| ≤ (m : ℝ)) ∧ |H ω| ≤ (m : ℝ)}

private lemma measurableSet_stepCube {d : ℕ} {m : MeasurableSpace Ω}
    {X : Ω → ℝ} {J : Ω → Fin d → ℝ} {H : Ω → ℝ}
    (hX : Measurable[m] X) (hJ : Measurable[m] J) (hH : Measurable[m] H) (k : ℕ) :
    MeasurableSet[m] (stepCube X J H k) := by
  have h1 : MeasurableSet[m] {ω : Ω | |X ω| ≤ (k : ℝ)} :=
    (continuous_abs.measurable.comp hX) measurableSet_Iic
  have h2 : MeasurableSet[m] {ω : Ω | ∀ i : Fin d, |J ω i| ≤ (k : ℝ)} := by
    have h_eq : {ω : Ω | ∀ i : Fin d, |J ω i| ≤ (k : ℝ)} =
        ⋂ i : Fin d, {ω : Ω | |J ω i| ≤ (k : ℝ)} := by
      ext ω
      simp
    rw [h_eq]
    exact MeasurableSet.iInter fun i ↦
      (continuous_abs.measurable.comp ((measurable_pi_apply i).comp hJ)) measurableSet_Iic
  have h3 : MeasurableSet[m] {ω : Ω | |H ω| ≤ (k : ℝ)} :=
    (continuous_abs.measurable.comp hH) measurableSet_Iic
  exact h1.inter (h2.inter h3)

private lemma measurable_prod_packStep {ℋ : MeasurableSpace Ω} (d : ℕ) :
    @Measurable (Ω × ℝ × (Fin d → ℝ) × ℝ) (Ω × (Fin (d + 2) → ℝ))
      (ℋ.prod inferInstance) (ℋ.prod inferInstance)
      (fun p : Ω × ℝ × (Fin d → ℝ) × ℝ ↦ (p.1, packStep p.2.1 p.2.2.1 p.2.2.2)) :=
  (@measurable_fst Ω (ℝ × (Fin d → ℝ) × ℝ) ℋ inferInstance).prodMk
    (continuous_packStep.measurable.comp
      (@measurable_snd Ω (ℝ × (Fin d → ℝ) × ℝ) ℋ inferInstance))

private lemma monotone_stepCube {d : ℕ} (X : Ω → ℝ) (J : Ω → Fin d → ℝ) (H : Ω → ℝ) :
    Monotone (stepCube X J H) := by
  intro m n hmn ω hω
  have h_cast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  exact ⟨hω.1.trans h_cast, fun i ↦ (hω.2.1 i).trans h_cast, hω.2.2.trans h_cast⟩

private lemma iUnion_stepCube {d : ℕ} (X : Ω → ℝ) (J : Ω → Fin d → ℝ) (H : Ω → ℝ) :
    (⋃ m : ℕ, stepCube X J H m) = Set.univ := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨m, hm⟩ := exists_nat_ge (max (max |X ω| |H ω|) (∑ i : Fin d, |J ω i|))
  refine ⟨m, ?_, fun i ↦ ?_, ?_⟩
  · exact (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  · exact (Finset.single_le_sum (fun k _ ↦ abs_nonneg (J ω k)) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans hm)
  · exact (le_max_right _ _).trans ((le_max_left _ _).trans hm)

/-- Regularity and conditional expectation characterization of a continuous version
$L(\omega, x, j, h)$ of $E[V(x, j, h) \mid \mathcal{H}]$ (`Lemma \ref{continuous_version}`). -/
def IsCondExpVersion {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (M : TransientMarket P ℱ) (d : ℕ) (ℋ : MeasurableSpace Ω)
    (G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ) (L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ) : Prop :=
  (∀ ω : Ω, Continuous (fun p : ℝ × (Fin d → ℝ) × ℝ ↦ L ω p.1 p.2.1 p.2.2)) ∧
    Measurable[ℋ.prod inferInstance]
      (fun p : Ω × ℝ × (Fin d → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    (∀ (x : ℝ) (j : Fin d → ℝ) (h : ℝ),
      P[fun ω ↦ singleStepPayoff M d G₀ ω x j h | ℋ] =ᵐ[P] fun ω ↦ L ω x j h)

/-- Unfolding characterization of `IsCondExpVersion`. -/
theorem isCondExpVersion_iff {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (M : TransientMarket P ℱ) (d : ℕ) (ℋ : MeasurableSpace Ω)
    (G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ) (L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ) :
    IsCondExpVersion M d ℋ G₀ L ↔
      (∀ ω : Ω, Continuous (fun p : ℝ × (Fin d → ℝ) × ℝ ↦ L ω p.1 p.2.1 p.2.2)) ∧
        Measurable[ℋ.prod inferInstance]
          (fun p : Ω × ℝ × (Fin d → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
        (∀ (x : ℝ) (j : Fin d → ℝ) (h : ℝ),
          P[fun ω ↦ singleStepPayoff M d G₀ ω x j h | ℋ] =ᵐ[P] fun ω ↦ L ω x j h) :=
  Iff.rfl

/-- Path continuity in `(x, j, h)` extracted from `IsCondExpVersion`. -/
theorem IsCondExpVersion.continuous {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} {ℋ : MeasurableSpace Ω}
    {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ}
    (hL : IsCondExpVersion M d ℋ G₀ L) (ω : Ω) :
    Continuous (fun p : ℝ × (Fin d → ℝ) × ℝ ↦ L ω p.1 p.2.1 p.2.2) :=
  hL.1 ω

/-- Joint measurability extracted from `IsCondExpVersion`. -/
theorem IsCondExpVersion.measurable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} {ℋ : MeasurableSpace Ω}
    {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ}
    (hL : IsCondExpVersion M d ℋ G₀ L) :
    Measurable[ℋ.prod inferInstance]
      (fun p : Ω × ℝ × (Fin d → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  hL.2.1

/-- Pointwise `P`-a.s. agreement with `P[V(x, j, h) | ℋ]` extracted from `IsCondExpVersion`. -/
theorem IsCondExpVersion.ae_eq_condExp {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {M : TransientMarket P ℱ} {d : ℕ} {ℋ : MeasurableSpace Ω}
    {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ}
    (hL : IsCondExpVersion M d ℋ G₀ L) (x : ℝ) (j : Fin d → ℝ) (h : ℝ) :
    P[fun ω ↦ singleStepPayoff M d G₀ ω x j h | ℋ] =ᵐ[P] fun ω ↦ L ω x j h :=
  hL.2.2 x j h

/-- Substitution of `ℋ`-measurable random variables `(X, J, H)` into `L` is `ℋ`-measurable. -/
theorem IsCondExpVersion.measurable_comp {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {M : TransientMarket P ℱ} {d : ℕ} {ℋ : MeasurableSpace Ω}
    {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ}
    (hL : IsCondExpVersion M d ℋ G₀ L)
    {X : Ω → ℝ} {J : Ω → Fin d → ℝ} {H : Ω → ℝ}
    (hX : Measurable[ℋ] X) (hJ : Measurable[ℋ] J) (hH : Measurable[ℋ] H) :
    Measurable[ℋ] (fun ω ↦ L ω (X ω) (J ω) (H ω)) :=
  hL.measurable.comp (measurable_id.prodMk (hX.prodMk (hJ.prodMk hH)))

/-- Simultaneous almost-sure global upper bound `L ω x j h ≤ C` for any `IsCondExpVersion`. -/
theorem IsCondExpVersion.ae_le_const {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L) :
    ∀ᵐ ω ∂P, ∀ (x : ℝ) (j : Fin d → ℝ) (h : ℝ), L ω x j h ≤ C := by
  have hℋm : ℋ ≤ mΩ := hℋ𝒢.trans h𝒢m
  let l : Ω → (Fin (d + 2) → ℝ) → ℝ := fun ω z ↦ L ω (unpackX z) (unpackJ z) (unpackH z)
  have h_pi : ∀ᵐ ω ∂P, ∀ z : Fin (d + 2) → ℝ, l ω z ≤ C :=
    ae_forall_le_of_ae_le_continuous_condExp (m := ℋ)
      (ae_of_all P fun ω ↦ (hL.continuous ω).comp continuous_unpack)
      (ae_of_all P fun _ ↦ continuous_const)
      (fun z ↦ singleStepPayoff_integrable_of_assumptions hd h𝒢m hA1 hA2 hA3
        (unpackX z) (unpackJ z) (unpackH z))
      (fun _ ↦ integrable_const C)
      (fun z ↦ (hA2.ae_singleStepPayoff_le_const M).mono fun ω hω ↦ hω _ _ _)
      (fun z ↦ hL.ae_eq_condExp (unpackX z) (unpackJ z) (unpackH z))
      (fun _ ↦ EventuallyEq.of_eq (condExp_const hℋm C))
  filter_upwards [h_pi] with ω hω x j h
  simpa only [l, unpackX_packStep, unpackJ_packStep, unpackH_packStep] using hω (packStep x j h)

/-- `Lemma \ref{continuous_version}`: under `HasStepRegularity`, `HasStepUpperEnvelope`, and
`HasStepLowerBound`, there exists a continuous, jointly measurable conditional expectation
version `L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ` satisfying `L ω x j h ≤ C` simultaneously for all
`(x, j, h)` `P`-almost surely. -/
theorem exists_continuous_condExpVersion {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀) :
    ∃ L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ,
      IsCondExpVersion M d ℋ G₀ L ∧
        ∀ᵐ ω ∂P, ∀ (x : ℝ) (j : Fin d → ℝ) (h : ℝ), L ω x j h ≤ C := by
  let V_vec : Ω → (Fin (d + 2) → ℝ) → ℝ := fun ω z ↦
    singleStepPayoff M d G₀ ω (unpackX z) (unpackJ z) (unpackH z)
  have hV_cont : ∀ᵐ ω ∂P, Continuous (V_vec ω) := by
    filter_upwards [hA1.ae_continuous_singleStepPayoff M] with ω hω
    exact hω.comp continuous_unpack
  have hV_meas : ∀ z : Fin (d + 2) → ℝ, AEMeasurable (fun ω ↦ V_vec ω z) P := fun z ↦
    (hA1.measurable_singleStepPayoff M hd h𝒢m (unpackX z) (unpackJ z) (unpackH z)).aemeasurable
  have hV_loc : ∀ N : ℕ, ∃ B_N : Ω → ℝ, Integrable B_N P ∧
      ∀ᵐ ω ∂P, ∀ z : Fin (d + 2) → ℝ, (∀ i : Fin (d + 2), |z i| ≤ (N : ℝ)) →
        |V_vec ω z| ≤ B_N ω := by
    intro N
    obtain ⟨L_N, hLN_int, _, hLN_ae⟩ := hA3.exists_singleStepPayoff_bound N
    refine ⟨fun ω ↦ |L_N ω| + |C|, hLN_int.abs.add (integrable_const |C|), ?_⟩
    filter_upwards [hLN_ae, hA2.ae_singleStepPayoff_le_const M] with ω hω_low hω_up z hz
    have h_unp : |unpackX z| ≤ (N : ℝ) ∧ (∀ i : Fin d, |unpackJ z i| ≤ (N : ℝ)) ∧
        |unpackH z| ≤ (N : ℝ) := by
      rw [← packStep_abs_le_iff, packStep_unpack]
      exact hz
    have h_lo := hω_low (unpackX z) h_unp.1 (unpackJ z) h_unp.2.1 (unpackH z) h_unp.2.2
    have h_hi := hω_up (unpackX z) (unpackJ z) (unpackH z)
    rw [abs_le]
    exact ⟨(by linarith [abs_nonneg C, neg_abs_le (L_N ω)]),
      h_hi.trans ((le_abs_self C).trans (le_add_of_nonneg_left (abs_nonneg (L_N ω))))⟩
  obtain ⟨l, hl_cont, hl_meas, hl_cond⟩ :=
    exists_continuous_condExp_piReal (d + 2) (m := ℋ) (P := P) hV_cont hV_meas hV_loc
  let L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ := fun ω x j h ↦ l ω (packStep x j h)
  have hL : IsCondExpVersion M d ℋ G₀ L := by
    refine ⟨fun ω ↦ (hl_cont ω).comp continuous_packStep,
      hl_meas.comp (measurable_prod_packStep d), fun x j h ↦ ?_⟩
    have h_eq : (fun ω ↦ singleStepPayoff M d G₀ ω x j h) =
        fun ω ↦ V_vec ω (packStep x j h) := by
      ext ω
      simp [V_vec, unpackX_packStep, unpackJ_packStep, unpackH_packStep]
    rw [h_eq]
    exact hl_cond (packStep x j h)
  exact ⟨L, hL, hL.ae_le_const hd hℋ𝒢 h𝒢m hA1 hA2 hA3⟩

/-- Ambient measurability of `fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω)` when `X, J, H`
are `ℋ`-measurable and `ℋ ≤ 𝒢 ≤ mΩ`. -/
theorem HasStepRegularity.measurable_singleStepPayoff_comp {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} (M : TransientMarket P ℱ) {d : ℕ}
    (hd : d < M.T) (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} (hA1 : HasStepRegularity P d 𝒢 G₀)
    {X : Ω → ℝ} {J : Ω → Fin d → ℝ} {H : Ω → ℝ}
    (hX : Measurable[ℋ] X) (hJ : Measurable[ℋ] J) (hH : Measurable[ℋ] H) :
    Measurable (fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω)) := by
  have hℋm : ℋ ≤ mΩ := hℋ𝒢.trans h𝒢m
  have hG₀_amb : Measurable (fun p : Ω × ℝ × (Fin (d + 1) → ℝ) ↦ G₀ p.1 p.2.1 p.2.2) :=
    hA1.measurable.mono (MeasurableSpace.prod_mono h𝒢m le_rfl) le_rfl
  have h_snoc_meas : Measurable (fun ω : Ω ↦ Fin.snoc (α := fun _ ↦ ℝ) (J ω) (H ω)) := by
    refine Measurable.of_eval fun i ↦ ?_
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simpa only [Fin.snoc_last] using hH.mono hℋm le_rfl
    · simpa only [Fin.snoc_castSucc, Function.comp_def] using
        (measurable_pi_apply k).comp (hJ.mono hℋm le_rfl)
  have h_inn_meas : Measurable (fun ω : Ω ↦
      innovation M d ω (Fin.snoc (α := fun _ ↦ ℝ) (J ω) (H ω))) := by
    have h_joint : Measurable (fun p : Ω × (Fin (d + 1) → ℝ) ↦ innovation M d p.1 p.2) :=
      (measurable_uncurry_of_continuous_of_measurable
        (fun ω ↦ continuous_innovation M d ω) (fun v ↦ measurable_innovation_ambient M hd v)).comp
        (measurable_snd.prodMk measurable_fst)
    exact h_joint.comp (measurable_id.prodMk h_snoc_meas)
  exact hG₀_amb.comp
    (measurable_id.prodMk (((hX.mono hℋm le_rfl).add h_inn_meas).prodMk h_snoc_meas))

/-- Integrability of the cube-truncated composition
`A_m.indicator (fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω))` for `ℋ`-measurable
`(X, J, H)`, where `A_m = {ω | |X ω| ≤ m ∧ (∀ i, |J ω i| ≤ m) ∧ |H ω| ≤ m}`. -/
theorem integrable_indicator_singleStepPayoff_comp {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {M : TransientMarket P ℱ}
    {d : ℕ} (hd : d < M.T) (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {X : Ω → ℝ} {J : Ω → Fin d → ℝ} {H : Ω → ℝ}
    (hX : Measurable[ℋ] X) (hJ : Measurable[ℋ] J) (hH : Measurable[ℋ] H) (m : ℕ) :
    Integrable
      ({ω : Ω | |X ω| ≤ (m : ℝ) ∧ (∀ i : Fin d, |J ω i| ≤ (m : ℝ)) ∧ |H ω| ≤ (m : ℝ)}.indicator
        (fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω))) P := by
  let A_m : Set Ω := stepCube X J H m
  change Integrable (A_m.indicator (fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω))) P
  have hAm : MeasurableSet A_m := hℋ𝒢.trans h𝒢m _ (measurableSet_stepCube hX hJ hH m)
  obtain ⟨L_m, hLm_int, _, hLm_ae⟩ := hA3.exists_singleStepPayoff_bound m
  have h_meas : Measurable
      (A_m.indicator (fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω))) :=
    (hA1.measurable_singleStepPayoff_comp M hd hℋ𝒢 h𝒢m hX hJ hH).indicator hAm
  refine integrable_of_le_of_le h_meas.aestronglyMeasurable ?_ ?_
    (hLm_int.neg.abs.neg) (integrable_const (max C 0))
  · filter_upwards [hLm_ae] with ω hω
    by_cases hωA : ω ∈ A_m
    · simp only [Set.indicator_of_mem hωA]
      have h_lo : L_m ω ≤ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω) :=
        hω (X ω) hωA.1 (J ω) hωA.2.1 (H ω) hωA.2.2
      have h_neg : (-fun a ↦ |(-L_m) a|) ω = -|L_m ω| := by simp
      rw [h_neg]
      exact (neg_abs_le (L_m ω)).trans h_lo
    · rw [Set.indicator_of_notMem hωA]
      exact neg_nonpos.mpr (abs_nonneg _)
  · filter_upwards [hA2.ae_singleStepPayoff_le_const M] with ω hω
    by_cases hωA : ω ∈ A_m
    · simp only [Set.indicator_of_mem hωA]
      exact (hω (X ω) (J ω) (H ω)).trans (le_max_left C 0)
    · rw [Set.indicator_of_notMem hωA]
      exact le_max_right C 0

private lemma condExp_simpleFunc_piReal_comp {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L)
    (s : @SimpleFunc Ω ℋ (Fin (d + 2) → ℝ)) :
    P[fun ω ↦ singleStepPayoff M d G₀ ω (unpackX (s ω)) (unpackJ (s ω)) (unpackH (s ω)) | ℋ] =ᵐ[P]
      fun ω ↦ L ω (unpackX (s ω)) (unpackJ (s ω)) (unpackH (s ω)) := by
  let R : Finset (Fin (d + 2) → ℝ) := @SimpleFunc.range Ω (Fin (d + 2) → ℝ) ℋ s
  let f_atom : (Fin (d + 2) → ℝ) → Ω → ℝ := fun c ω ↦
    (s ⁻¹' {c}).indicator
      (fun ω' ↦ singleStepPayoff M d G₀ ω' (unpackX c) (unpackJ c) (unpackH c)) ω
  let g_atom : (Fin (d + 2) → ℝ) → Ω → ℝ := fun c ω ↦
    (s ⁻¹' {c}).indicator (fun ω' ↦ L ω' (unpackX c) (unpackJ c) (unpackH c)) ω
  have h_sum_f :
      (fun ω ↦ singleStepPayoff M d G₀ ω (unpackX (s ω)) (unpackJ (s ω)) (unpackH (s ω))) =
        ∑ c ∈ R, f_atom c := by
    ext ω
    simp only [Finset.sum_apply, f_atom]
    rw [Finset.sum_eq_single (s ω)]
    · simp
    · intro c _ hne
      simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro hnot
      exact False.elim (hnot (@SimpleFunc.mem_range_self Ω (Fin (d + 2) → ℝ) ℋ s ω))
  have h_sum_g :
      (fun ω ↦ L ω (unpackX (s ω)) (unpackJ (s ω)) (unpackH (s ω))) =
        ∑ c ∈ R, g_atom c := by
    ext ω
    simp only [Finset.sum_apply, g_atom]
    rw [Finset.sum_eq_single (s ω)]
    · simp
    · intro c _ hne
      simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro hnot
      exact False.elim (hnot (@SimpleFunc.mem_range_self Ω (Fin (d + 2) → ℝ) ℋ s ω))
  rw [h_sum_f, h_sum_g]
  have h_fiber : ∀ c : Fin (d + 2) → ℝ, MeasurableSet[ℋ] (s ⁻¹' {c}) := fun c ↦
    @SimpleFunc.measurableSet_fiber Ω (Fin (d + 2) → ℝ) ℋ s c
  have h_atom_int : ∀ c ∈ R, Integrable (f_atom c) P := fun c _ ↦
    (singleStepPayoff_integrable_of_assumptions hd h𝒢m hA1 hA2 hA3
      (unpackX c) (unpackJ c) (unpackH c)).indicator
      (hℋ𝒢.trans h𝒢m _ (h_fiber c))
  have h_each : ∀ c ∈ R, P[f_atom c | ℋ] =ᵐ[P] g_atom c := by
    intro c _
    have h_base := singleStepPayoff_integrable_of_assumptions hd h𝒢m hA1 hA2 hA3
      (unpackX c) (unpackJ c) (unpackH c)
    refine (condExp_indicator h_base (h_fiber c)).trans ?_
    filter_upwards [hL.ae_eq_condExp (unpackX c) (unpackJ c) (unpackH c)] with ω hω
    by_cases hmem : ω ∈ s ⁻¹' {c}
    · simp only [g_atom, Set.indicator_of_mem hmem, hω]
    · simp only [g_atom, Set.indicator_of_notMem hmem]
  have h_sum_ae : ∀ S : Finset (Fin (d + 2) → ℝ),
      (∀ c ∈ S, P[f_atom c | ℋ] =ᵐ[P] g_atom c) →
      (∑ c ∈ S, P[f_atom c | ℋ]) =ᵐ[P] ∑ c ∈ S, g_atom c := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert c S hc ih =>
      intro hS
      simp only [Finset.sum_insert hc]
      exact (hS c (Finset.mem_insert_self c S)).add
        (ih fun c' hc' ↦ hS c' (Finset.mem_insert_of_mem hc'))
  exact (condExp_finsetSum h_atom_int ℋ).trans (h_sum_ae R h_each)

private lemma ae_forall_cube_abs_le_condExp {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L) (m : ℕ) :
    ∃ B : Ω → ℝ, Integrable B P ∧
      ∀ᵐ ω ∂P, ∀ z : Fin (d + 2) → ℝ, (∀ i : Fin (d + 2), |z i| ≤ (m : ℝ)) →
        |L ω (unpackX z) (unpackJ z) (unpackH z)| ≤ B ω := by
  obtain ⟨L_m, hLm_int, _, hLm_ae⟩ := hA3.exists_singleStepPayoff_bound m
  refine ⟨P[fun ω' ↦ |L_m ω'| + |C| | ℋ], integrable_condExp, ?_⟩
  let l : Ω → (Fin (d + 2) → ℝ) → ℝ := fun ω z ↦ L ω (unpackX z) (unpackJ z) (unpackH z)
  let K_m : Set (Fin (d + 2) → ℝ) := {z : Fin (d + 2) → ℝ | ∀ i : Fin (d + 2), |z i| ≤ (m : ℝ)}
  have h_env : ∀ᵐ ω ∂P, ∀ z : K_m, |l ω z.1| ≤ P[fun ω' ↦ |L_m ω'| + |C| | ℋ] ω := by
    refine ae_forall_abs_le_condExp_of_continuous (m := ℋ)
      (ae_of_all P fun ω ↦ ((hL.continuous ω).comp continuous_unpack).comp continuous_subtype_val)
      (fun z ↦ singleStepPayoff_integrable_of_assumptions hd h𝒢m hA1 hA2 hA3
        (unpackX z.1) (unpackJ z.1) (unpackH z.1))
      (hLm_int.abs.add (integrable_const |C|))
      (fun z ↦ ?_)
      (fun z ↦ hL.ae_eq_condExp (unpackX z.1) (unpackJ z.1) (unpackH z.1))
    filter_upwards [hLm_ae, hA2.ae_singleStepPayoff_le_const M] with ω hω_lo hω_up
    have h_unp : |unpackX z.1| ≤ (m : ℝ) ∧ (∀ i : Fin d, |unpackJ z.1 i| ≤ (m : ℝ)) ∧
        |unpackH z.1| ≤ (m : ℝ) := by
      rw [← packStep_abs_le_iff, packStep_unpack]
      exact z.2
    have h1 := hω_lo (unpackX z.1) h_unp.1 (unpackJ z.1) h_unp.2.1 (unpackH z.1) h_unp.2.2
    have h2 := hω_up (unpackX z.1) (unpackJ z.1) (unpackH z.1)
    rw [abs_le]
    exact ⟨(by linarith [abs_nonneg C, neg_abs_le (L_m ω)]),
      h2.trans ((le_abs_self C).trans (le_add_of_nonneg_left (abs_nonneg (L_m ω))))⟩
  filter_upwards [h_env] with ω hω z hz
  exact hω ⟨z, hz⟩

/-- Equation `\eqref{berak}` on truncating cubes `A_m = {|X| ≤ m, |J| ≤ m, |H| ≤ m}`: for any
`ℋ`-measurable `X, J, H` and any `m : ℕ`,
`P[A_m.indicator (V(X, J, H)) | ℋ] =ᵐ[P] A_m.indicator (L(X, J, H))`. -/
theorem condExp_indicator_singleStepPayoff_ae_eq {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L)
    {X : Ω → ℝ} {J : Ω → Fin d → ℝ} {H : Ω → ℝ}
    (hX : Measurable[ℋ] X) (hJ : Measurable[ℋ] J) (hH : Measurable[ℋ] H) (m : ℕ) :
    P[{ω : Ω | |X ω| ≤ (m : ℝ) ∧ (∀ i : Fin d, |J ω i| ≤ (m : ℝ)) ∧ |H ω| ≤ (m : ℝ)}.indicator
        (fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω)) | ℋ] =ᵐ[P]
      {ω : Ω | |X ω| ≤ (m : ℝ) ∧ (∀ i : Fin d, |J ω i| ≤ (m : ℝ)) ∧ |H ω| ≤ (m : ℝ)}.indicator
        (fun ω ↦ L ω (X ω) (J ω) (H ω)) := by
  have hℋm : ℋ ≤ mΩ := hℋ𝒢.trans h𝒢m
  let A_m : Set Ω := stepCube X J H m
  have hAm_ℋ : MeasurableSet[ℋ] A_m := measurableSet_stepCube hX hJ hH m
  let Z : Ω → Fin (d + 2) → ℝ := fun ω ↦ packStep (X ω) (J ω) (H ω)
  let Z_m : Ω → Fin (d + 2) → ℝ := A_m.indicator Z
  have hZm_meas : Measurable[ℋ] Z_m :=
    (continuous_packStep.measurable.comp (hX.prodMk (hJ.prodMk hH))).indicator hAm_ℋ
  have hZm_sm : StronglyMeasurable[ℋ] Z_m := hZm_meas.stronglyMeasurable
  have hZm_bound : ∀ ω : Ω, ‖Z_m ω‖ ≤ (m : ℝ) := by
    intro ω
    rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg m)]
    intro i
    by_cases hωA : ω ∈ A_m
    · simp only [Z_m, Set.indicator_of_mem hωA, Z, Real.norm_eq_abs]
      exact (packStep_abs_le_iff (X ω) (J ω) (H ω) (m : ℝ)).mpr hωA i
    · simp [Z_m, Set.indicator_of_notMem hωA]
  let Z_n := hZm_sm.approxBounded (m : ℝ)
  have hZn_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z_n n ω) atTop (𝓝 (Z_m ω)) :=
    hZm_sm.tendsto_approxBounded_ae (Eventually.of_forall hZm_bound)
  have hZn_bound : ∀ n ω, ‖Z_n n ω‖ ≤ (m : ℝ) :=
    hZm_sm.norm_approxBounded_le (Nat.cast_nonneg m)
  obtain ⟨L_m, hLm_int, _, hLm_ae⟩ := hA3.exists_singleStepPayoff_bound m
  obtain ⟨B_g, hBg_int, hBg_ae⟩ :=
    ae_forall_cube_abs_le_condExp hd h𝒢m hA1 hA2 hA3 hL m
  let l : Ω → (Fin (d + 2) → ℝ) → ℝ := fun ω z ↦ L ω (unpackX z) (unpackJ z) (unpackH z)
  have hl_cont : ∀ ω : Ω, Continuous (l ω) := fun ω ↦ (hL.continuous ω).comp continuous_unpack
  let fs : ℕ → Ω → ℝ := fun n ω ↦
    singleStepPayoff M d G₀ ω (unpackX (Z_n n ω)) (unpackJ (Z_n n ω)) (unpackH (Z_n n ω))
  let gs : ℕ → Ω → ℝ := fun n ω ↦ l ω (Z_n n ω)
  let f : Ω → ℝ := fun ω ↦
    singleStepPayoff M d G₀ ω (unpackX (Z_m ω)) (unpackJ (Z_m ω)) (unpackH (Z_m ω))
  let g : Ω → ℝ := fun ω ↦ l ω (Z_m ω)
  have h_cube_f : ∀ {W : Ω → Fin (d + 2) → ℝ}, (∀ ω, ‖W ω‖ ≤ (m : ℝ)) →
      ∀ᵐ ω ∂P, ‖singleStepPayoff M d G₀ ω (unpackX (W ω)) (unpackJ (W ω)) (unpackH (W ω))‖ ≤
        |L_m ω| + |C| := by
    intro W hW
    filter_upwards [hLm_ae, hA2.ae_singleStepPayoff_le_const M] with ω hω_lo hω_up
    have hz : ∀ i : Fin (d + 2), |W ω i| ≤ (m : ℝ) := fun i ↦ by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (W ω) i).trans (hW ω)
    have h_unp : |unpackX (W ω)| ≤ (m : ℝ) ∧
        (∀ i : Fin d, |unpackJ (W ω) i| ≤ (m : ℝ)) ∧ |unpackH (W ω)| ≤ (m : ℝ) := by
      rw [← packStep_abs_le_iff, packStep_unpack]
      exact hz
    have h1 := hω_lo (unpackX (W ω)) h_unp.1 (unpackJ (W ω)) h_unp.2.1 (unpackH (W ω)) h_unp.2.2
    have h2 := hω_up (unpackX (W ω)) (unpackJ (W ω)) (unpackH (W ω))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(by linarith [abs_nonneg C, neg_abs_le (L_m ω)]),
      h2.trans ((le_abs_self C).trans (le_add_of_nonneg_left (abs_nonneg (L_m ω))))⟩
  have h_cube_g : ∀ {W : Ω → Fin (d + 2) → ℝ}, (∀ ω, ‖W ω‖ ≤ (m : ℝ)) →
      ∀ᵐ ω ∂P, ‖l ω (W ω)‖ ≤ B_g ω := by
    intro W hW
    filter_upwards [hBg_ae] with ω hω
    have hz : ∀ i : Fin (d + 2), |W ω i| ≤ (m : ℝ) := fun i ↦ by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (W ω) i).trans (hW ω)
    simpa [Real.norm_eq_abs, l] using hω (W ω) hz
  have hZn_meas : ∀ n : ℕ, Measurable[ℋ] (Z_n n) := fun n ↦
    @SimpleFunc.measurable Ω (Fin (d + 2) → ℝ) ℋ _ (Z_n n)
  have hfs_int : ∀ n : ℕ, Integrable (fs n) P := fun n ↦
    Integrable.mono' (hLm_int.abs.add (integrable_const |C|))
      (hA1.measurable_singleStepPayoff_comp M hd hℋ𝒢 h𝒢m
        (measurable_unpack_X (hZn_meas n))
        (measurable_unpack_J (hZn_meas n))
        (measurable_unpack_H (hZn_meas n))).aestronglyMeasurable
      (h_cube_f (hZn_bound n))
  have hgs_meas_ℋ : ∀ n : ℕ, Measurable[ℋ] (gs n) := fun n ↦
    hL.measurable_comp
      (measurable_unpack_X (hZn_meas n))
      (measurable_unpack_J (hZn_meas n))
      (measurable_unpack_H (hZn_meas n))
  have hgs_int : ∀ n : ℕ, Integrable (gs n) P := fun n ↦
    Integrable.mono' hBg_int ((hgs_meas_ℋ n).mono hℋm le_rfl).aestronglyMeasurable
      (h_cube_g (hZn_bound n))
  have hf_int : Integrable f P :=
    Integrable.mono' (hLm_int.abs.add (integrable_const |C|))
      (hA1.measurable_singleStepPayoff_comp M hd hℋ𝒢 h𝒢m
        (measurable_unpack_X hZm_meas)
        (measurable_unpack_J hZm_meas)
        (measurable_unpack_H hZm_meas)).aestronglyMeasurable
      (h_cube_f hZm_bound)
  have hg_meas_ℋ : Measurable[ℋ] g :=
    hL.measurable_comp
      (measurable_unpack_X hZm_meas)
      (measurable_unpack_J hZm_meas)
      (measurable_unpack_H hZm_meas)
  have hg_int : Integrable g P :=
    Integrable.mono' hBg_int ((hg_meas_ℋ.mono hℋm le_rfl).aestronglyMeasurable)
      (h_cube_g hZm_bound)
  have h_lim_eq : P[f | ℋ] =ᵐ[P] P[g | ℋ] :=
    tendsto_condExp_unique fs gs f g hfs_int hgs_int
      (by
        filter_upwards [hA1.ae_continuous_singleStepPayoff M, hZn_tendsto] with ω hω_cont hω_lim
        exact ((hω_cont.comp continuous_unpack).tendsto (Z_m ω)).comp hω_lim)
      (by
        filter_upwards [hZn_tendsto] with ω hω_lim
        exact ((hl_cont ω).tendsto (Z_m ω)).comp hω_lim)
      (fun ω ↦ |L_m ω| + |C|) (hLm_int.abs.add (integrable_const |C|)) B_g hBg_int
      (fun n ↦ h_cube_f (hZn_bound n)) (fun n ↦ h_cube_g (hZn_bound n))
      (fun n ↦ by
        have h1 := condExp_simpleFunc_piReal_comp hd hℋ𝒢 h𝒢m hA1 hA2 hA3 hL (Z_n n)
        have h2 : P[gs n | ℋ] = gs n :=
          condExp_of_stronglyMeasurable hℋm (hgs_meas_ℋ n).stronglyMeasurable (hgs_int n)
        rw [h2]
        exact h1)
  have h_ind_f :
      A_m.indicator (fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω)) = A_m.indicator f := by
    ext ω
    by_cases hωA : ω ∈ A_m
    · simp [A_m, f, Z_m, Z, Set.indicator_of_mem hωA, unpackX_packStep, unpackJ_packStep,
        unpackH_packStep]
    · simp [Set.indicator_of_notMem hωA]
  have h_ind_g : A_m.indicator (fun ω ↦ L ω (X ω) (J ω) (H ω)) = A_m.indicator g := by
    ext ω
    by_cases hωA : ω ∈ A_m
    · simp [A_m, g, l, Z_m, Z, Set.indicator_of_mem hωA, unpackX_packStep, unpackJ_packStep,
        unpackH_packStep]
    · simp [Set.indicator_of_notMem hωA]
  change P[A_m.indicator (fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω)) | ℋ] =ᵐ[P]
    A_m.indicator (fun ω ↦ L ω (X ω) (J ω) (H ω))
  rw [h_ind_f, h_ind_g]
  refine (condExp_indicator hf_int hAm_ℋ).trans ?_
  refine (EventuallyEq.indicator h_lim_eq).trans ?_
  rw [condExp_of_stronglyMeasurable hℋm hg_meas_ℋ.stronglyMeasurable hg_int]

/-- Equation `\eqref{berak}` when the `ℋ`-measurable arguments `(X, J, H)` are almost surely
bounded: `P[V(X, J, H) | ℋ] =ᵐ[P] L(X, J, H)`. -/
theorem condExp_singleStepPayoff_ae_eq_of_bdd {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L)
    {X : Ω → ℝ} {J : Ω → Fin d → ℝ} {H : Ω → ℝ}
    (hX : Measurable[ℋ] X) (hJ : Measurable[ℋ] J) (hH : Measurable[ℋ] H)
    {m : ℕ} (hbdd : ∀ᵐ ω ∂P, |X ω| ≤ (m : ℝ) ∧ (∀ i : Fin d, |J ω i| ≤ (m : ℝ)) ∧ |H ω| ≤ (m : ℝ)) :
    P[fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω) | ℋ] =ᵐ[P]
      fun ω ↦ L ω (X ω) (J ω) (H ω) := by
  let A_m : Set Ω := stepCube X J H m
  have h_ind_V :
      (fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω)) =ᵐ[P]
        A_m.indicator (fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω)) := by
    filter_upwards [hbdd] with ω hω
    have hmem : ω ∈ A_m := hω
    simp [Set.indicator_of_mem hmem]
  have h_ind_L :
      A_m.indicator (fun ω ↦ L ω (X ω) (J ω) (H ω)) =ᵐ[P]
        fun ω ↦ L ω (X ω) (J ω) (H ω) := by
    filter_upwards [hbdd] with ω hω
    have hmem : ω ∈ A_m := hω
    simp [Set.indicator_of_mem hmem]
  exact (condExp_congr_ae h_ind_V).trans
    ((condExp_indicator_singleStepPayoff_ae_eq hd hℋ𝒢 h𝒢m hA1 hA2 hA3
      hL hX hJ hH m).trans h_ind_L)

/-- For all `ℋ`-measurable `(X, J, H)` (including unbounded strategies), `V(X, J, H)` is
`P`-integrable if and only if `L(X, J, H)` is `P`-integrable, and their extended expectations
coincide: `expectedUtility P (V(X, J, H)) = expectedUtility P (L(X, J, H))`. -/
theorem integrable_singleStepPayoff_comp_iff_and_expectedUtility_eq {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L)
    {X : Ω → ℝ} {J : Ω → Fin d → ℝ} {H : Ω → ℝ}
    (hX : Measurable[ℋ] X) (hJ : Measurable[ℋ] J) (hH : Measurable[ℋ] H) :
    (Integrable (fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω)) P ↔
        Integrable (fun ω ↦ L ω (X ω) (J ω) (H ω)) P) ∧
      expectedUtility P (fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω)) =
        expectedUtility P (fun ω ↦ L ω (X ω) (J ω) (H ω)) := by
  have hℋm : ℋ ≤ mΩ := hℋ𝒢.trans h𝒢m
  let V_comp : Ω → ℝ := fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω)
  let L_comp : Ω → ℝ := fun ω ↦ L ω (X ω) (J ω) (H ω)
  have hV_meas : Measurable V_comp :=
    hA1.measurable_singleStepPayoff_comp M hd hℋ𝒢 h𝒢m hX hJ hH
  have hL_comp_meas : Measurable L_comp :=
    (hL.measurable_comp hX hJ hH).mono hℋm le_rfl
  have hV_le_C : ∀ᵐ ω ∂P, V_comp ω ≤ C :=
    (hA2.ae_singleStepPayoff_le_const M).mono fun ω hω ↦ hω (X ω) (J ω) (H ω)
  have hL_le_C : ∀ᵐ ω ∂P, L_comp ω ≤ C :=
    (hL.ae_le_const hd hℋ𝒢 h𝒢m hA1 hA2 hA3).mono fun ω hω ↦ hω (X ω) (J ω) (H ω)
  let A : ℕ → Set Ω := stepCube X J H
  have hA_meas : ∀ m : ℕ, MeasurableSet (A m) := fun m ↦
    hℋm (A m) (measurableSet_stepCube hX hJ hH m)
  have h_set_int_eq : ∀ m : ℕ, ∫ ω in A m, V_comp ω ∂P = ∫ ω in A m, L_comp ω ∂P := by
    intro m
    have h_ce := condExp_indicator_singleStepPayoff_ae_eq hd hℋ𝒢 h𝒢m hA1 hA2 hA3 hL hX hJ hH m
    have h_int_eq : ∫ ω, P[(A m).indicator V_comp | ℋ] ω ∂P =
        ∫ ω, (A m).indicator L_comp ω ∂P :=
      integral_congr_ae h_ce
    rw [integral_condExp hℋm, integral_indicator (hA_meas m),
      integral_indicator (hA_meas m)] at h_int_eq
    exact h_int_eq
  have h_gap_lint_eq :
      ∫⁻ ω, ENNReal.ofReal (C - V_comp ω) ∂P = ∫⁻ ω, ENNReal.ofReal (C - L_comp ω) ∂P := by
    have h_m_eq : ∀ m : ℕ,
        ∫⁻ ω, (A m).indicator (fun ω' ↦ ENNReal.ofReal (C - V_comp ω')) ω ∂P =
          ∫⁻ ω, (A m).indicator (fun ω' ↦ ENNReal.ofReal (C - L_comp ω')) ω ∂P := by
      intro m
      rw [lintegral_indicator (hA_meas m), lintegral_indicator (hA_meas m)]
      have hV_on : IntegrableOn V_comp (A m) P :=
        (integrable_indicator_iff (hA_meas m)).mp
          (integrable_indicator_singleStepPayoff_comp hd hℋ𝒢 h𝒢m hA1 hA2 hA3 hX hJ hH m)
      have hL_on : IntegrableOn L_comp (A m) P := by
        have h_ce := condExp_indicator_singleStepPayoff_ae_eq hd hℋ𝒢 h𝒢m hA1 hA2 hA3 hL hX hJ hH m
        exact (integrable_indicator_iff (hA_meas m)).mp (integrable_condExp.congr h_ce)
      have hCV_on : IntegrableOn (fun ω ↦ C - V_comp ω) (A m) P :=
        (integrable_const C).integrableOn.sub hV_on
      have hCL_on : IntegrableOn (fun ω ↦ C - L_comp ω) (A m) P :=
        (integrable_const C).integrableOn.sub hL_on
      have h_real_eq : ∫ ω in A m, (C - V_comp ω) ∂P = ∫ ω in A m, (C - L_comp ω) ∂P := by
        rw [integral_sub (integrable_const C).integrableOn hV_on,
          integral_sub (integrable_const C).integrableOn hL_on, h_set_int_eq m]
      rw [← ofReal_integral_eq_lintegral_ofReal hCV_on
            (ae_restrict_of_ae (hV_le_C.mono fun _ hω ↦ sub_nonneg.mpr hω)),
          ← ofReal_integral_eq_lintegral_ofReal hCL_on
            (ae_restrict_of_ae (hL_le_C.mono fun _ hω ↦ sub_nonneg.mpr hω)), h_real_eq]
    have h_sup_eq : ∀ g : Ω → ℝ≥0∞,
        (⨆ m : ℕ, (A m).indicator g) = g := by
      intro g
      ext ω
      simp only [iSup_apply]
      have h_mem : ω ∈ ⋃ m : ℕ, A m := by
        rw [iUnion_stepCube]
        exact Set.mem_univ ω
      obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp h_mem
      refine le_antisymm
        (iSup_le fun m ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ bot_le)) ?_
      exact le_iSup_of_le m₀ (by simp [Set.indicator_of_mem hm₀])
    have hV_gap_meas : Measurable (fun ω' ↦ ENNReal.ofReal (C - V_comp ω')) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub hV_meas)
    have hL_gap_meas : Measurable (fun ω' ↦ ENNReal.ofReal (C - L_comp ω')) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub hL_comp_meas)
    calc ∫⁻ ω, ENNReal.ofReal (C - V_comp ω) ∂P
      _ = ∫⁻ ω, (⨆ m : ℕ, (A m).indicator (fun ω' ↦ ENNReal.ofReal (C - V_comp ω'))) ω ∂P := by
        rw [h_sup_eq]
      _ = ⨆ m : ℕ, ∫⁻ ω, (A m).indicator (fun ω' ↦ ENNReal.ofReal (C - V_comp ω')) ω ∂P := by
        simpa only [iSup_apply] using
          lintegral_iSup (μ := P) (m := mΩ) (fun m ↦ hV_gap_meas.indicator (hA_meas m))
            (fun m n hmn ω ↦ Set.indicator_le_indicator_of_subset
              (monotone_stepCube X J H hmn) zero_le ω)
      _ = ⨆ m : ℕ, ∫⁻ ω, (A m).indicator (fun ω' ↦ ENNReal.ofReal (C - L_comp ω')) ω ∂P := by
        simp_rw [h_m_eq]
      _ = ∫⁻ ω, (⨆ m : ℕ, (A m).indicator (fun ω' ↦ ENNReal.ofReal (C - L_comp ω'))) ω ∂P := by
        simpa only [iSup_apply] using
          (lintegral_iSup (μ := P) (m := mΩ) (fun m ↦ hL_gap_meas.indicator (hA_meas m))
            (fun m n hmn ω ↦ Set.indicator_le_indicator_of_subset
              (monotone_stepCube X J H hmn) zero_le ω)).symm
      _ = ∫⁻ ω, ENNReal.ofReal (C - L_comp ω) ∂P := by rw [h_sup_eq]
  have hCV_meas : Measurable (fun ω ↦ C - V_comp ω) := measurable_const.sub hV_meas
  have hCL_meas : Measurable (fun ω ↦ C - L_comp ω) := measurable_const.sub hL_comp_meas
  have h_gap_int_iff :
      Integrable (fun ω ↦ C - V_comp ω) P ↔ Integrable (fun ω ↦ C - L_comp ω) P := by
    rw [← lintegral_ofReal_ne_top_iff_integrable hCV_meas.aestronglyMeasurable
          (hV_le_C.mono fun _ hω ↦ sub_nonneg.mpr hω),
        ← lintegral_ofReal_ne_top_iff_integrable hCL_meas.aestronglyMeasurable
          (hL_le_C.mono fun _ hω ↦ sub_nonneg.mpr hω),
        h_gap_lint_eq]
  have h_int_iff : Integrable V_comp P ↔ Integrable L_comp P := by
    constructor
    · intro hV
      have hCL := h_gap_int_iff.mp ((integrable_const C).sub hV)
      have h_eq : L_comp = fun ω ↦ C - (C - L_comp ω) := by ext ω; ring
      rw [h_eq]; exact (integrable_const C).sub hCL
    · intro hL'
      have hCV := h_gap_int_iff.mpr ((integrable_const C).sub hL')
      have h_eq : V_comp = fun ω ↦ C - (C - V_comp ω) := by ext ω; ring
      rw [h_eq]; exact (integrable_const C).sub hCV
  refine ⟨h_int_iff, ?_⟩
  change expectedUtility P V_comp = expectedUtility P L_comp
  by_cases hV_int : Integrable V_comp P
  · have hL_int : Integrable L_comp P := h_int_iff.mp hV_int
    rw [expectedUtility_eq_integral hV_int, expectedUtility_eq_integral hL_int,
      EReal.coe_eq_coe_iff]
    have hCV : Integrable (fun ω ↦ C - V_comp ω) P := (integrable_const C).sub hV_int
    have hCL : Integrable (fun ω ↦ C - L_comp ω) P := (integrable_const C).sub hL_int
    have h_gap_real_eq : ∫ ω, (C - V_comp ω) ∂P = ∫ ω, (C - L_comp ω) ∂P := by
      have h1 := ofReal_integral_eq_lintegral_ofReal hCV
        (hV_le_C.mono fun _ hω ↦ sub_nonneg.mpr hω)
      have h2 := ofReal_integral_eq_lintegral_ofReal hCL
        (hL_le_C.mono fun _ hω ↦ sub_nonneg.mpr hω)
      rw [h_gap_lint_eq, ← h2] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg_of_ae (hV_le_C.mono fun _ hω ↦ sub_nonneg.mpr hω))
        (integral_nonneg_of_ae (hL_le_C.mono fun _ hω ↦ sub_nonneg.mpr hω))).mp h1
    rw [integral_sub (integrable_const C) hV_int,
        integral_sub (integrable_const C) hL_int] at h_gap_real_eq
    linarith
  · have hL_nint : ¬Integrable L_comp P := fun hL' ↦ hV_int (h_int_iff.mpr hL')
    rw [expectedUtility_eq_bot hV_meas hV_le_C hV_int,
        expectedUtility_eq_bot hL_comp_meas hL_le_C hL_nint]

/-- Integrability equivalence `Integrable (V(X, J, H)) P ↔ Integrable (L(X, J, H)) P` for
`ℋ`-measurable `(X, J, H)`. -/
theorem integrable_singleStepPayoff_comp_iff {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L)
    {X : Ω → ℝ} {J : Ω → Fin d → ℝ} {H : Ω → ℝ}
    (hX : Measurable[ℋ] X) (hJ : Measurable[ℋ] J) (hH : Measurable[ℋ] H) :
    Integrable (fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω)) P ↔
      Integrable (fun ω ↦ L ω (X ω) (J ω) (H ω)) P :=
  (integrable_singleStepPayoff_comp_iff_and_expectedUtility_eq hd hℋ𝒢 h𝒢m hA1 hA2 hA3 hL hX hJ hH).1

/-- Extended-real expected utility equality
`expectedUtility P (V(X, J, H)) = expectedUtility P (L(X, J, H))` for all `ℋ`-measurable
`(X, J, H)`. -/
theorem expectedUtility_singleStepPayoff_comp_eq {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L)
    {X : Ω → ℝ} {J : Ω → Fin d → ℝ} {H : Ω → ℝ}
    (hX : Measurable[ℋ] X) (hJ : Measurable[ℋ] J) (hH : Measurable[ℋ] H) :
    expectedUtility P (fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω)) =
      expectedUtility P (fun ω ↦ L ω (X ω) (J ω) (H ω)) :=
  (integrable_singleStepPayoff_comp_iff_and_expectedUtility_eq hd hℋ𝒢 h𝒢m hA1 hA2 hA3 hL hX hJ hH).2

/-- Equation `\eqref{berak}` whenever `V(X, J, H)` is `P`-integrable:
`P[V(X, J, H) | ℋ] =ᵐ[P] L(X, J, H)`. -/
theorem condExp_singleStepPayoff_ae_eq_of_integrable {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L)
    {X : Ω → ℝ} {J : Ω → Fin d → ℝ} {H : Ω → ℝ}
    (hX : Measurable[ℋ] X) (hJ : Measurable[ℋ] J) (hH : Measurable[ℋ] H)
    (hV_int : Integrable (fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω)) P) :
    P[fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω) | ℋ] =ᵐ[P]
      fun ω ↦ L ω (X ω) (J ω) (H ω) := by
  have hℋm : ℋ ≤ mΩ := hℋ𝒢.trans h𝒢m
  let V_comp : Ω → ℝ := fun ω ↦ singleStepPayoff M d G₀ ω (X ω) (J ω) (H ω)
  let L_comp : Ω → ℝ := fun ω ↦ L ω (X ω) (J ω) (H ω)
  have hL_int : Integrable L_comp P :=
    (integrable_singleStepPayoff_comp_iff hd hℋ𝒢 h𝒢m hA1 hA2 hA3 hL hX hJ hH).mp hV_int
  let A : ℕ → Set Ω := stepCube X J H
  have hA_ev : ∀ ω : Ω, ∀ᶠ m : ℕ in atTop, ω ∈ A m := by
    intro ω
    have h_mem : ω ∈ ⋃ m : ℕ, A m := by rw [iUnion_stepCube]; exact Set.mem_univ ω
    obtain ⟨m₀, hm₀⟩ := Set.mem_iUnion.mp h_mem
    exact Filter.eventually_atTop.mpr ⟨m₀, fun m hm ↦ monotone_stepCube X J H hm hm₀⟩
  have hPL : P[L_comp | ℋ] = L_comp :=
    condExp_of_stronglyMeasurable hℋm (hL.measurable_comp hX hJ hH).stronglyMeasurable hL_int
  have h_ind_lim : ∀ (f : Ω → ℝ) (ω : Ω),
      Tendsto (fun m : ℕ ↦ (A m).indicator f ω) atTop (𝓝 (f ω)) := fun f ω ↦
    tendsto_const_nhds.congr' ((hA_ev ω).mono fun _ hm ↦ (Set.indicator_of_mem hm _).symm)
  change P[V_comp | ℋ] =ᵐ[P] L_comp
  rw [← hPL]
  refine tendsto_condExp_unique (fun m ↦ (A m).indicator V_comp)
    (fun m ↦ (A m).indicator L_comp) V_comp L_comp
    (fun m ↦ integrable_indicator_singleStepPayoff_comp hd hℋ𝒢 h𝒢m hA1 hA2 hA3 hX hJ hH m)
    (fun m ↦ integrable_condExp.congr
      (condExp_indicator_singleStepPayoff_ae_eq hd hℋ𝒢 h𝒢m hA1 hA2 hA3 hL hX hJ hH m))
    (Eventually.of_forall (h_ind_lim V_comp)) (Eventually.of_forall (h_ind_lim L_comp))
    (fun ω ↦ ‖V_comp ω‖) hV_int.norm (fun ω ↦ ‖L_comp ω‖) hL_int.norm
    (fun _ ↦ Eventually.of_forall fun ω ↦ norm_indicator_le_norm_self V_comp ω)
    (fun _ ↦ Eventually.of_forall fun ω ↦ norm_indicator_le_norm_self L_comp ω)
    (fun m ↦ ?_)
  have h1 := condExp_indicator_singleStepPayoff_ae_eq hd hℋ𝒢 h𝒢m hA1 hA2 hA3 hL hX hJ hH m
  have h2 : P[(A m).indicator L_comp | ℋ] =ᵐ[P] (A m).indicator (P[L_comp | ℋ]) :=
    condExp_indicator hL_int (measurableSet_stepCube hX hJ hH m)
  rw [hPL] at h2
  exact h1.trans h2.symm

end ContinuousVersion

/-! ### 3. Monotonicity and Ruin at Large Trade Sizes
(`\ref{lemma::monotonicity_}` & `\ref{lemma::infinite_loss}`) -/

section MonotonicityAndInfiniteLoss

variable {Ω : Type*}

/-- `Lemma \ref{lemma::monotonicity_}`: outside a single `P`-null set, `x ↦ L ω x j h` is
monotone for every `j : Fin d → ℝ` and `h : ℝ`. -/
theorem condExpVersion_mono {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L) :
    ∀ᵐ ω ∂P, ∀ (x₁ x₂ : ℝ), x₁ ≤ x₂ → ∀ (j : Fin d → ℝ) (h : ℝ), L ω x₁ j h ≤ L ω x₂ j h := by
  have h_rat : ∀ᵐ ω ∂P,
      ∀ (q₁ q₂ : ℚ) (qj : Fin d → ℚ) (qh : ℚ), q₁ ≤ q₂ →
        L ω (q₁ : ℝ) (fun i ↦ (qj i : ℝ)) (qh : ℝ) ≤
          L ω (q₂ : ℝ) (fun i ↦ (qj i : ℝ)) (qh : ℝ) := by
    rw [ae_all_iff]; intro q₁
    rw [ae_all_iff]; intro q₂
    rw [ae_all_iff]; intro qj
    rw [ae_all_iff]; intro qh
    by_cases hq : q₁ ≤ q₂
    · have hqR : (q₁ : ℝ) ≤ (q₂ : ℝ) := Rat.cast_le.mpr hq
      have h_le_V :
          (fun ω ↦ singleStepPayoff M d G₀ ω (q₁ : ℝ) (fun i ↦ (qj i : ℝ)) (qh : ℝ)) ≤ᵐ[P]
            fun ω ↦ singleStepPayoff M d G₀ ω (q₂ : ℝ) (fun i ↦ (qj i : ℝ)) (qh : ℝ) := by
        filter_upwards [hA1.ae_monotone_singleStepPayoff M] with ω hω
        exact hω (fun i ↦ (qj i : ℝ)) (qh : ℝ) hqR
      have h_ce_mono := condExp_mono (m := ℋ)
        (singleStepPayoff_integrable_of_assumptions hd h𝒢m hA1 hA2 hA3
          (q₁ : ℝ) (fun i ↦ (qj i : ℝ)) (qh : ℝ))
        (singleStepPayoff_integrable_of_assumptions hd h𝒢m hA1 hA2 hA3
          (q₂ : ℝ) (fun i ↦ (qj i : ℝ)) (qh : ℝ))
        h_le_V
      filter_upwards [hL.ae_eq_condExp (q₁ : ℝ) (fun i ↦ (qj i : ℝ)) (qh : ℝ),
        hL.ae_eq_condExp (q₂ : ℝ) (fun i ↦ (qj i : ℝ)) (qh : ℝ), h_ce_mono] with
        ω hω₁ hω₂ hω₃ _
      simpa only [← hω₁, ← hω₂] using hω₃
    · exact Eventually.of_forall fun _ hbad ↦ False.elim (hq hbad)
  filter_upwards [h_rat] with ω hω x₁ x₂ hx j h
  have h_approx : ∀ n : ℕ, ∃ (q₁ q₂ : ℚ) (qj : Fin d → ℚ) (qh : ℚ), q₁ ≤ q₂ ∧
      |(q₁ : ℝ) - x₁| < 1 / ((n : ℝ) + 1) ∧ |(q₂ : ℝ) - x₂| < 1 / ((n : ℝ) + 1) ∧
      (∀ i : Fin d, |(qj i : ℝ) - j i| < 1 / ((n : ℝ) + 1)) ∧
      |(qh : ℝ) - h| < 1 / ((n : ℝ) + 1) := by
    intro n
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self x₁ hε)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right x₂ hε)
    have h_j : ∀ i : Fin d, ∃ r : ℚ, |(r : ℝ) - j i| < 1 / ((n : ℝ) + 1) := fun i ↦ by
      obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn (sub_lt_self (j i) hε)
      exact ⟨r, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    choose qj hqj using h_j
    obtain ⟨qh, hqh_lo, hqh_hi⟩ := exists_rat_btwn (sub_lt_self h hε)
    exact ⟨q₁, q₂, qj, qh, Rat.cast_le.mp (hq₁_hi.le.trans (hx.trans hq₂_lo.le)),
      abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
      hqj, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q₁ q₂ qj qh hq₁₂ hq₁_err hq₂_err hqj_err hqh_err using h_approx
  have h_rat_lim : ∀ (x : ℝ) (q : ℕ → ℚ),
      (∀ n : ℕ, |(q n : ℝ) - x| < 1 / ((n : ℝ) + 1)) →
      Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 x) := fun x q hq ↦
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa [Real.norm_eq_abs] using (hq n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat)
  have h_lim_j : Tendsto (fun n : ℕ ↦ (fun i : Fin d ↦ (qj n i : ℝ))) atTop (𝓝 j) :=
    tendsto_pi_nhds.mpr fun i ↦ h_rat_lim (j i) (fun n ↦ qj n i) (fun n ↦ hqj_err n i)
  have h_cont : ∀ (x₀ : ℝ) (qx : ℕ → ℚ),
      (∀ n : ℕ, |(qx n : ℝ) - x₀| < 1 / ((n : ℝ) + 1)) →
      Tendsto (fun n : ℕ ↦ L ω (qx n : ℝ) (fun i ↦ (qj n i : ℝ)) (qh n : ℝ))
        atTop (𝓝 (L ω x₀ j h)) := by
    intro x₀ qx hqx
    have ht := (hL.continuous ω).tendsto (x₀, (j, h))
    rw [nhds_prod_eq, nhds_prod_eq] at ht
    exact ht.comp ((h_rat_lim x₀ qx hqx).prodMk (h_lim_j.prodMk (h_rat_lim h qh hqh_err)))
  exact le_of_tendsto_of_tendsto (h_cont x₁ q₁ hq₁_err) (h_cont x₂ q₂ hq₂_err)
    (Eventually.of_forall fun n ↦ hω (q₁ n) (q₂ n) (qj n) (qh n) (hq₁₂ n))

private lemma tendsto_atTop_of_antitone_subseq {a : ℕ → ℝ} (ha : Antitone a)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) {l : ℝ}
    (hφ_lim : Tendsto (fun k ↦ a (φ k)) atTop (𝓝 l)) :
    Tendsto a atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop] at hφ_lim ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hφ_lim ε hε
  refine ⟨φ K, fun n hn ↦ ?_⟩
  have h_le_2 : a n ≤ a (φ K) := ha hn
  have h_le_1 : a (φ (K + n)) ≤ a n :=
    ha ((Nat.le_add_left n K).trans (hφ_mono.id_le (K + n)))
  have h_K_dist := abs_lt.mp (by simpa [Real.dist_eq] using hK K le_rfl)
  have h_Kn_dist := abs_lt.mp (by simpa [Real.dist_eq] using hK (K + n) (Nat.le_add_right K n))
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Quantifier form of `Lemma \ref{lemma::infinite_loss}`: outside a single `P`-null set, for
every wealth level `x : ℝ` and target level `M₀ : ℝ`, there exists `K : ℝ` such that
`L ω x j h ≤ M₀` simultaneously for all `j : Fin d → ℝ` and all `h : ℝ` with `K ≤ |h|`. -/
theorem exists_bound_condExpVersion_le {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L) :
    ∀ᵐ ω ∂P, ∀ (x M₀ : ℝ), ∃ K : ℝ, ∀ h : ℝ, K ≤ |h| → ∀ j : Fin d → ℝ, L ω x j h ≤ M₀ := by
  have hℋm : ℋ ≤ mΩ := hℋ𝒢.trans h𝒢m
  have hd1_ge : 1 ≤ d + 1 := Nat.le_add_left 1 d
  have hd1_le : d + 1 ≤ M.T := hd
  have h_grid : ∀ (m k : ℕ), ∀ᵐ ω ∂P,
      ∃ K : ℝ, ∀ h : ℝ, K ≤ |h| → ∀ j : Fin d → ℝ, L ω (m : ℝ) j h ≤ -(k : ℝ) := by
    intro m k
    let K₀ : ℝ := (k : ℝ) + 1
    let B_seq : ℕ → Ω → ℝ := fun n ω ↦
      (M.price (d + 1) ω) ^ 2 * M.depth (d + 1) ω / 2 -
        (n : ℝ) ^ 2 / (2 * M.depth (d + 1) ω)
    let Z_seq : ℕ → Ω → ℝ := fun n ω ↦ max (Gbar₀ ω ((m : ℝ) + B_seq n ω)) (-K₀)
    have hB_meas : ∀ n : ℕ, Measurable (B_seq n) := fun n ↦
      (((M.price_measurable hd1_le).pow_const 2).mul
        (M.depth_measurable hd1_ge hd1_le) |>.div_const 2).sub
        (measurable_const.div (measurable_const.mul (M.depth_measurable hd1_ge hd1_le)))
    have hZ_meas : ∀ n : ℕ, Measurable (Z_seq n) := fun n ↦
      (hA2.measurable.comp (measurable_id.prodMk (measurable_const.add (hB_meas n)))).max
        measurable_const
    have hZ_bound : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖Z_seq n ω‖ ≤ max |C| K₀ := by
      intro n
      filter_upwards [hA2.ae_envelope_le] with ω hω
      have h1 : -K₀ ≤ Z_seq n ω := le_max_right _ _
      have h2 : Z_seq n ω ≤ max C (-K₀) := max_le_max_right (-K₀) (hω _)
      have hK₀_nn : 0 ≤ K₀ := by positivity
      have hK₀_le : K₀ ≤ max |C| K₀ := le_max_right |C| K₀
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(neg_le_neg hK₀_le).trans h1,
        h2.trans (max_le ((le_abs_self C).trans (le_max_left |C| K₀)) (by linarith))⟩
    have hZ_int : ∀ n : ℕ, Integrable (Z_seq n) P := fun n ↦
      Integrable.mono' (integrable_const (max |C| K₀)) (hZ_meas n).aestronglyMeasurable
        (hZ_bound n)
    have hZ_anti : ∀ᵐ ω ∂P, Antitone (fun n ↦ Z_seq n ω) := by
      filter_upwards [hA2.ae_monotone] with ω hω_mono n₁ n₂ hn
      have hδ : 0 < M.depth (d + 1) ω := M.depth_pos (d + 1) hd1_ge hd1_le ω
      have hn_sq : (n₁ : ℝ) ^ 2 ≤ (n₂ : ℝ) ^ 2 := by gcongr
      have hB_le : B_seq n₂ ω ≤ B_seq n₁ ω := by
        dsimp [B_seq]
        have h_div : (n₁ : ℝ) ^ 2 / (2 * M.depth (d + 1) ω) ≤
            (n₂ : ℝ) ^ 2 / (2 * M.depth (d + 1) ω) :=
          div_le_div_of_nonneg_right hn_sq (by positivity)
        linarith
      exact max_le_max_right (-K₀) (hω_mono (add_le_add_right hB_le (m : ℝ)))
    have hZ_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z_seq n ω) atTop (𝓝 (-K₀)) := by
      filter_upwards [hA2.ae_tendsto_atBot] with ω hω_bot
      have hδ : 0 < M.depth (d + 1) ω := M.depth_pos (d + 1) hd1_ge hd1_le ω
      have h_sq_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      have h_div_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / (2 * M.depth (d + 1) ω)) atTop atTop :=
        h_sq_top.atTop_div_const (by positivity)
      have h_arg_bot : Tendsto (fun n : ℕ ↦ (m : ℝ) + B_seq n ω) atTop atBot := by
        have h_sub : Tendsto (fun n : ℕ ↦
            ((m : ℝ) + (M.price (d + 1) ω) ^ 2 * M.depth (d + 1) ω / 2) +
              -((n : ℝ) ^ 2 / (2 * M.depth (d + 1) ω))) atTop atBot :=
          tendsto_const_nhds.add_atBot (Filter.tendsto_neg_atTop_atBot.comp h_div_top)
        refine h_sub.congr fun n ↦ ?_
        dsimp [B_seq]
        ring
      have h_ev : ∀ᶠ n : ℕ in atTop, Z_seq n ω = -K₀ := by
        filter_upwards [tendsto_atBot.mp (hω_bot.comp h_arg_bot) (-K₀)] with n hn
        exact max_eq_right hn
      exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)
    let Y_seq : ℕ → Ω → ℝ := fun n ↦ P[Z_seq n | ℋ]
    have hY_anti : ∀ᵐ ω ∂P, Antitone (fun n ↦ Y_seq n ω) := by
      have h_step : ∀ n : ℕ, Y_seq (n + 1) ≤ᵐ[P] Y_seq n := fun n ↦
        condExp_mono (hZ_int (n + 1)) (hZ_int n) (hZ_anti.mono fun _ hω ↦ hω (Nat.le_succ n))
      filter_upwards [ae_all_iff.mpr h_step] with ω hω
      exact antitone_nat_of_succ_le hω
    have hY_L1 : Tendsto (fun n ↦ condExpL1 hℋm P (Z_seq n)) atTop
        (𝓝 (condExpL1 hℋm P (fun _ ↦ -K₀))) :=
      tendsto_condExpL1_of_dominated_convergence hℋm (fun _ ↦ max |C| K₀)
        (fun n ↦ (hZ_meas n).aestronglyMeasurable) (integrable_const (max |C| K₀))
        hZ_bound hZ_lim
    obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hY_L1).exists_seq_tendsto_ae
    have hY_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y_seq n ω) atTop (𝓝 (-K₀)) := by
      have h_ce_eq : ∀ n : ℕ, Y_seq n =ᵐ[P] condExpL1 hℋm P (Z_seq n) := fun n ↦
        condExp_ae_eq_condExpL1 hℋm (Z_seq n)
      have h_lim_eq : (condExpL1 hℋm P (fun _ ↦ -K₀) : Ω → ℝ) =ᵐ[P] fun _ ↦ -K₀ :=
        (condExp_ae_eq_condExpL1 hℋm (fun _ ↦ -K₀)).symm.trans
          (EventuallyEq.of_eq (condExp_const hℋm (-K₀)))
      filter_upwards [hY_anti, ae_all_iff.mpr h_ce_eq, hφ_ae, h_lim_eq] with
        ω hω_anti hω_ce hω_φ hω_lim
      have h_sub : Tendsto (fun r ↦ Y_seq (φ r) ω) atTop (𝓝 (-K₀)) := by
        rw [← hω_lim]
        exact hω_φ.congr fun r ↦ (hω_ce (φ r)).symm
      exact tendsto_atTop_of_antitone_subseq hω_anti hφ_mono h_sub
    have hL_le_Y : ∀ N : ℕ, ∀ᵐ ω ∂P,
        ∀ (j : Fin d → ℝ) (h : ℝ), (N : ℝ) ≤ |h| → L ω (m : ℝ) j h ≤ Y_seq N ω := by
      intro N
      let clampN : ℝ → ℝ := fun r ↦ max (N : ℝ) (|r|)
      have h_all_sign : ∀ (s : ℝ), |s| = 1 → ∀ᵐ ω ∂P,
          ∀ p : (Fin d → ℝ) × ℝ, L ω (m : ℝ) p.1 (s * clampN p.2) ≤ Y_seq N ω := by
        intro s hs
        have h_pt : ∀ p : (Fin d → ℝ) × ℝ,
            (fun ω ↦ L ω (m : ℝ) p.1 (s * clampN p.2)) ≤ᵐ[P] Y_seq N := by
          intro p
          have h_abs_ge : (N : ℝ) ≤ |s * clampN p.2| := by
            dsimp [clampN]
            have h_nn : 0 ≤ max (N : ℝ) (|p.2|) := le_max_of_le_right (abs_nonneg p.2)
            rw [abs_mul, hs, one_mul, abs_of_nonneg h_nn]
            exact le_max_left _ _
          have h_dom : (fun ω ↦ singleStepPayoff M d G₀ ω (m : ℝ) p.1 (s * clampN p.2)) ≤ᵐ[P]
              Z_seq N := by
            filter_upwards [hA2.ae_monotone, hA2.ae_le_envelope] with ω hω_mono hω_env
            have h1 : singleStepPayoff M d G₀ ω (m : ℝ) p.1 (s * clampN p.2) ≤
                Gbar₀ ω ((m : ℝ) + innovation M d ω
                  (Fin.snoc (α := fun _ ↦ ℝ) p.1 (s * clampN p.2))) :=
              hω_env _ _
            have h2 : (m : ℝ) + innovation M d ω
                (Fin.snoc (α := fun _ ↦ ℝ) p.1 (s * clampN p.2)) ≤
                (m : ℝ) + B_seq N ω :=
              add_le_add_right ((innovation_le_lambda M hd ω p.1 (s * clampN p.2)).trans
                (lambdaBound_le_quad_split M hd1_ge hd1_le ω h_abs_ge)) (m : ℝ)
            exact h1.trans ((hω_mono h2).trans (le_max_left _ _))
          have h_ce_mono := condExp_mono (m := ℋ)
            (singleStepPayoff_integrable_of_assumptions hd h𝒢m hA1 hA2 hA3
              (m : ℝ) p.1 (s * clampN p.2))
            (hZ_int N) h_dom
          filter_upwards [hL.ae_eq_condExp (m : ℝ) p.1 (s * clampN p.2), h_ce_mono] with
            ω hω₁ hω₂
          simpa only [← hω₁] using hω₂
        exact ae_forall_le_of_ae_le_continuous
          (ae_of_all P fun ω ↦ (hL.continuous ω).comp
            (continuous_const.prodMk (continuous_fst.prodMk
              (continuous_const.mul (continuous_const.max (continuous_abs.comp continuous_snd))))))
          (ae_of_all P fun _ ↦ continuous_const) h_pt
      filter_upwards [h_all_sign 1 abs_one, h_all_sign (-1) (by simp)] with ω hω_pos hω_neg j h hh
      rcases le_total 0 h with hh0 | hh0
      · have h_cl : (1 : ℝ) * clampN h = h := by
          dsimp [clampN]
          rw [one_mul, max_eq_right hh, abs_of_nonneg hh0]
        simpa only [h_cl] using hω_pos (j, h)
      · have h_cl : (-1 : ℝ) * clampN h = h := by
          dsimp [clampN]
          rw [max_eq_right hh, abs_of_nonpos hh0]
          ring
        simpa only [h_cl] using hω_neg (j, h)
    filter_upwards [hY_lim, ae_all_iff.mpr hL_le_Y] with ω hω_lim hω_le
    obtain ⟨N, hN⟩ := ((tendsto_order.mp hω_lim).2 (-(k : ℝ)) (by dsimp [K₀]; linarith)).exists
    exact ⟨(N : ℝ), fun h hh j ↦ (hω_le N j h hh).trans hN.le⟩
  filter_upwards [condExpVersion_mono hd h𝒢m hA1 hA2 hA3 hL,
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun k ↦ h_grid m k] with ω hω_mono hω_grid x M₀
  obtain ⟨m, hm⟩ := exists_nat_ge x
  obtain ⟨k, hk⟩ := exists_nat_ge (-M₀)
  obtain ⟨K, hK⟩ := hω_grid m k
  exact ⟨K, fun h hh j ↦ (hω_mono x (m : ℝ) hm j h).trans ((hK h hh j).trans (by linarith))⟩

/-- `Lemma \ref{lemma::infinite_loss}`: outside a single `P`-null set, for every wealth level
`x : ℝ`, `sup_{j ∈ ℝ^d} L ω x j h → -∞` as `|h| → ∞`. -/
theorem condExpVersion_tendsto_atBot_iSup {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} {d : ℕ} (hd : d < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin (d + 1) → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P d 𝒢 G₀) (hA2 : HasStepUpperEnvelope P d C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M d 𝒢 G₀)
    {L : Ω → ℝ → (Fin d → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M d ℋ G₀ L) :
    ∀ᵐ ω ∂P, ∀ x : ℝ,
      Tendsto (fun h : ℝ ↦ sSup (Set.range (fun j : Fin d → ℝ ↦ L ω x j h)))
        (cobounded ℝ) atBot := by
  filter_upwards [exists_bound_condExpVersion_le hd hℋ𝒢 h𝒢m hA1 hA2 hA3 hL] with ω hω x
  rw [tendsto_atBot]; intro M₀
  obtain ⟨K, hK⟩ := hω x M₀
  filter_upwards [eventually_cobounded_le_norm K] with h hh
  exact csSup_le (Set.range_nonempty _) fun _ ⟨j, hj⟩ ↦
    hj ▸ hK h (by simpa [Real.norm_eq_abs] using hh) j

/-- Specialization of `Lemma \ref{lemma::infinite_loss}` to the initial step `t = 1` (`d = 0`),
where `j : Fin 0 → ℝ` is trivial and `L ω x 0 h → -∞` as `|h| → ∞`. -/
theorem condExpVersion_tendsto_atBot_of_zero {ℋ 𝒢 mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {M : TransientMarket P ℱ} (h0 : 0 < M.T)
    (hℋ𝒢 : ℋ ≤ 𝒢) (h𝒢m : 𝒢 ≤ mΩ)
    {C : ℝ} {G₀ : Ω → ℝ → (Fin 1 → ℝ) → ℝ} {Gbar₀ : Ω → ℝ → ℝ}
    (hA1 : HasStepRegularity P 0 𝒢 G₀) (hA2 : HasStepUpperEnvelope P 0 C G₀ Gbar₀)
    (hA3 : HasStepLowerBound P M 0 𝒢 G₀)
    {L : Ω → ℝ → (Fin 0 → ℝ) → ℝ → ℝ} (hL : IsCondExpVersion M 0 ℋ G₀ L) :
    ∀ᵐ ω ∂P, ∀ x : ℝ, Tendsto (fun h : ℝ ↦ L ω x 0 h) (cobounded ℝ) atBot := by
  filter_upwards [exists_bound_condExpVersion_le h0 hℋ𝒢 h𝒢m hA1 hA2 hA3 hL] with ω hω x
  rw [tendsto_atBot]; intro M₀
  obtain ⟨K, hK⟩ := hω x M₀
  filter_upwards [eventually_cobounded_le_norm K] with h hh
  exact hK h (by simpa [Real.norm_eq_abs] using hh) 0

end MonotonicityAndInfiniteLoss

end Papers.arxiv_2511_12093
