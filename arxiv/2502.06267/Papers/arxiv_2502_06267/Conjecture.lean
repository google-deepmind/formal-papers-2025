module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Gavish, Guy Katriel, "Optimal
   regulation in a periodic environment: insights from a simple model", arXiv:2502.06267 (v2),
   https://arxiv.org/abs/2502.06267v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06267.ODEFoundation
public import Papers.arxiv_2502_06267.Existence
public import Papers.arxiv_2502_06267.SingleJumpAtom
public import Papers.arxiv_2502_06267.PositiveComparison

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.CompleteLattice
import Mathlib.Topology.Order.LeftRightLim

/-!
# Effort-Monotonicity Conjecture and Measure-Domination Consequences

This module formalizes the open effort-monotonicity conjecture and its structural consequences
discussed in Section 5 of Gavish and Katriel, *"Optimal regulation in a periodic environment:
insights from a simple model"* (`arXiv:2502.06267v2`, lines 2071–2104), under standard Lean
axioms.

In Mathlib's right-continuous convention $\alpha(t+) = \alpha(t)$, a profile
$\alpha \in \mathcal{M}(T)$ satisfies $\mu_\alpha((t, s]) = \alpha(s) - \alpha(t)$ and
$\mu_\alpha([t, s)) = \alpha(s-) - \alpha(t-)$. Quantified over all $t < s$, domination on
$[t, s)$, domination on $(t, s]$, increment domination
$\alpha_1(s) - \alpha_1(t) \le \alpha_2(s) - \alpha_2(t)$, and Borel measure domination
$\mu_{\alpha_1} \le \mu_{\alpha_2}$ are all equivalent (`PeriodicStieltjes.measure_le_iff_sub_le`,
`PeriodicStieltjes.measure_le_iff_measure_Ico_le`,
`PeriodicStieltjes.measure_le_iff_measure_Ioc_le`), while global strict measure inequality
$\mu_{\alpha_{\mathrm{opt},\bar\eta_1}} < \mu_{\alpha_{\mathrm{opt},\bar\eta_2}}$ holds since
$T\bar\eta_1 < T\bar\eta_2$ (`measure_lt_of_conjecture`).

## Main declarations

- `PeriodicStieltjes.subOfSubLe`, `PeriodicStieltjes.measure_le_iff_sub_le`,
  `PeriodicStieltjes.measure_le_iff_measure_Ioc_le`,
  `PeriodicStieltjes.measure_le_iff_measure_Ico_le`: equivalence of Borel measure domination,
  half-open interval domination on $(t, s]$ and $[t, s)$, and cumulative increment domination.
- `MonotoneEffortConjecture`, `UniversalMonotoneEffortConjecture`,
  `monotoneEffortConjecture_iff_measure_le`, `monotoneEffortConjecture_iff_measure_Ico_le`:
  canonical `Prop` formulations of the open effort-monotonicity conjecture.
- `activeSupport_mono_of_conjecture`, `hasDerivAt_mono_of_conjecture`,
  `deriv_mono_of_conjecture`, `ae_deriv_mono_of_conjecture`, `density_ae_mono_of_conjecture`,
  `jump_mono_of_conjecture`, `rightLim_sub_leftLim_mono_of_conjecture`,
  `measure_singleton_mono_of_conjecture`, `not_continuousAt_of_conjecture`: unconditional proofs
  that Observations (1), (2), and (3) follow from `MonotoneEffortConjecture`.
- `isExistenceData_const`, `optControl_const_apply`, `monotoneEffortConjecture_const`:
  unconditional verification of `MonotoneEffortConjecture` for autonomous constant data.
- `not_strict_sub_lt_of_activeSupport_ne_univ`, `counterexample_conjecture_strict_lt`,
  `counterexample_conjecture_strict_lt_regular`: counterexamples refuting equivalence with the
  strict inequality $\alpha_1(s) - \alpha_1(t) < \alpha_2(s) - \alpha_2(t)$ on intervals inside
  holiday regions.

## Source correspondence

- `PeriodicControl_preprint.tex`, §5 (`\label{conj:1}`, lines 2095–2103):
  `PeriodicStieltjes.measure_le_iff_sub_le`, `PeriodicStieltjes.measure_le_iff_measure_Ico_le`,
  `MonotoneEffortConjecture`, `UniversalMonotoneEffortConjecture`,
  `monotoneEffortConjecture_iff_measure_le`, `counterexample_conjecture_strict_lt`,
  `counterexample_conjecture_strict_lt_regular`.
- `PeriodicControl_preprint.tex`, §5, Observations (1)–(3) (lines 2076–2093):
  `activeSupport_mono_of_conjecture`, `hasDerivAt_mono_of_conjecture`,
  `deriv_mono_of_conjecture`, `ae_deriv_mono_of_conjecture`, `density_ae_mono_of_conjecture`,
  `jump_mono_of_conjecture`, `rightLim_sub_leftLim_mono_of_conjecture`,
  `measure_singleton_mono_of_conjecture`, `not_continuousAt_of_conjecture`.

## Formalization Notes

In `PeriodicControl_preprint.tex` (§5, lines 2098–2099), the displayed
reformulation prints strict `$<$` (`\alpha_{opt,\bar\eta_1}(s) - \alpha_{opt,\bar\eta_1}(t) <
\alpha_{opt,\bar\eta_2}(s) - \alpha_{opt,\bar\eta_2}(t)`) after `"or, equivalently"` following
`$\mu_{\alpha_{opt,\bar\eta_1}}([t,s)) \le \mu_{\alpha_{opt,\bar\eta_2}}([t,s))$`. Non-strict
`$\le$` is required whenever $(t, s)$ avoids $\Omega(\alpha_{\mathrm{opt},\bar\eta_2})$:
`counterexample_conjecture_strict_lt` gives an unconditional piecewise-regular counterexample on
`sawtoothDownInflow` where non-strict domination holds for $0 < \bar\eta_1 < \bar\eta_2 < \eta_0$
while both increments vanish on $[\tfrac{1}{8}, \tfrac{1}{4}]$, and
`counterexample_conjecture_strict_lt_regular` shows the same failure on smooth `IsRegularData`
whenever $\Omega(\alpha_{\mathrm{opt},\bar\eta_2}) \ne \mathbb{R}$.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology ENNReal

namespace Papers.arxiv_2502_06267

/-! ### Measure-domination equivalences and consequences on `PeriodicStieltjes` -/

namespace PeriodicStieltjes

/-- Difference profile $\alpha_2 - \alpha_1 \in \mathcal{M}(T)$ of two cumulative effort profiles
when increments of $\alpha_1$ are dominated by increments of $\alpha_2$. -/
def subOfSubLe {T : ℝ} (α₁ α₂ : PeriodicStieltjes T)
    (h : ∀ ⦃t s : ℝ⦄, t ≤ s → α₁ s - α₁ t ≤ α₂ s - α₂ t) : PeriodicStieltjes T where
  toStieltjes :=
    { toFun := fun t ↦ α₂ t - α₁ t
      mono' := fun _ _ hts ↦ by linarith [h hts]
      right_continuous' := fun t ↦ (α₂.right_continuous t).sub (α₁.right_continuous t) }
  apply_zero' := by simp
  add_period' := fun t ↦ by
    change α₂ (t + T) - α₁ (t + T) = (α₂ t - α₁ t) + (α₂ T - α₁ T)
    rw [α₁.add_period, α₂.add_period]; ring

@[simp]
lemma subOfSubLe_apply {T : ℝ} (α₁ α₂ : PeriodicStieltjes T)
    (h : ∀ ⦃t s : ℝ⦄, t ≤ s → α₁ s - α₁ t ≤ α₂ s - α₂ t) (t : ℝ) :
    subOfSubLe α₁ α₂ h t = α₂ t - α₁ t := by rfl

lemma measure_eq_add_subOfSubLe {T : ℝ} (α₁ α₂ : PeriodicStieltjes T)
    (h : ∀ ⦃t s : ℝ⦄, t ≤ s → α₁ s - α₁ t ≤ α₂ s - α₂ t) :
    α₂.measure = α₁.measure + (subOfSubLe α₁ α₂ h).measure := by
  have hst : α₂.toStieltjes = α₁.toStieltjes + (subOfSubLe α₁ α₂ h).toStieltjes := by
    ext t; change α₂ t = α₁ t + (α₂ t - α₁ t); ring
  rw [measure_def, measure_def, measure_def, hst, StieltjesFunction.measure_add]

private lemma tendsto_leftLim_add_right {T : ℝ} (α : PeriodicStieltjes T) (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ leftLim α (x + ε)) (𝓝[>] 0) (𝓝 (α x)) := by
  have hshift : Tendsto (fun ε : ℝ ↦ x + ε) (𝓝[>] 0) (𝓝[≥] x) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [add_zero] using
          ((continuous_const_add x).continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ (hε : 0 < _) ↦ (lt_add_of_pos_right x hε).le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((α.right_continuous x).tendsto.comp hshift)
    (eventually_nhdsWithin_of_forall fun _ (hε : 0 < _) ↦
      α.mono.le_leftLim (lt_add_of_pos_right x hε))
    (eventually_nhdsWithin_of_forall fun _ _ ↦ α.mono.leftLim_le le_rfl)

theorem sub_le_iff_lt {T : ℝ} (α₁ α₂ : PeriodicStieltjes T) :
    (∀ t s : ℝ, t ≤ s → α₁ s - α₁ t ≤ α₂ s - α₂ t) ↔
      ∀ t s : ℝ, t < s → α₁ s - α₁ t ≤ α₂ s - α₂ t :=
  ⟨fun h t s hts ↦ h t s hts.le, fun h t s hts ↦
    (eq_or_lt_of_le hts).elim (fun heq ↦ by simp [heq]) (h t s)⟩

/-- Borel measure domination $\mu_{\alpha_1} \le \mu_{\alpha_2}$ is equivalent to cumulative
increment domination $\alpha_1(s) - \alpha_1(t) \le \alpha_2(s) - \alpha_2(t)$ for all
$t \le s$. -/
theorem measure_le_iff_sub_le {T : ℝ} (α₁ α₂ : PeriodicStieltjes T) :
    α₁.measure ≤ α₂.measure ↔ ∀ t s : ℝ, t ≤ s → α₁ s - α₁ t ≤ α₂ s - α₂ t := by
  refine ⟨fun hle t s hts ↦ ?_, fun hsub ↦ ?_⟩
  · have hmeas := Measure.measure_mono_left hle (Ioc t s)
    rwa [α₁.measure_Ioc, α₂.measure_Ioc,
      ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (α₂.mono hts))] at hmeas
  · rw [measure_eq_add_subOfSubLe α₁ α₂ fun _ _ hts ↦ hsub _ _ hts]
    exact Measure.le_add_right le_rfl

theorem measure_le_iff_sub_le_of_lt {T : ℝ} (α₁ α₂ : PeriodicStieltjes T) :
    α₁.measure ≤ α₂.measure ↔ ∀ t s : ℝ, t < s → α₁ s - α₁ t ≤ α₂ s - α₂ t :=
  (measure_le_iff_sub_le α₁ α₂).trans (sub_le_iff_lt α₁ α₂)

theorem measure_Ioc_le_iff_sub_le {T : ℝ} (α₁ α₂ : PeriodicStieltjes T) :
    (∀ t s : ℝ, t < s → α₁.measure (Ioc t s) ≤ α₂.measure (Ioc t s)) ↔
      ∀ t s : ℝ, t ≤ s → α₁ s - α₁ t ≤ α₂ s - α₂ t := by
  refine ⟨fun hIoc t s hts ↦ ?_, fun hsub t s hts ↦ ?_⟩
  · rcases eq_or_lt_of_le hts with rfl | hlt
    · simp
    · have hmeas := hIoc t s hlt
      rwa [α₁.measure_Ioc, α₂.measure_Ioc,
        ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (α₂.mono hlt.le))] at hmeas
  · rw [α₁.measure_Ioc, α₂.measure_Ioc]; exact ENNReal.ofReal_le_ofReal (hsub t s hts.le)

theorem measure_Ico_le_iff_sub_le {T : ℝ} (α₁ α₂ : PeriodicStieltjes T) :
    (∀ t s : ℝ, t < s → α₁.measure (Ico t s) ≤ α₂.measure (Ico t s)) ↔
      ∀ t s : ℝ, t ≤ s → α₁ s - α₁ t ≤ α₂ s - α₂ t := by
  refine ⟨fun hIco t s hts ↦ ?_, fun hsub t s _ ↦
    Measure.measure_mono_left ((measure_le_iff_sub_le α₁ α₂).mpr hsub) (Ico t s)⟩
  rcases eq_or_lt_of_le hts with rfl | hlt
  · simp
  · refine le_of_tendsto_of_tendsto
      ((tendsto_leftLim_add_right α₁ s).sub (tendsto_leftLim_add_right α₁ t))
      ((tendsto_leftLim_add_right α₂ s).sub (tendsto_leftLim_add_right α₂ t))
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
    have hmeas := hIco (t + ε) (s + ε) (by linarith)
    rwa [α₁.measure_Ico, α₂.measure_Ico, ENNReal.ofReal_le_ofReal_iff
      (sub_nonneg.mpr (α₂.mono.leftLim (by linarith)))] at hmeas

/-- Borel measure domination $\mu_{\alpha_1} \le \mu_{\alpha_2}$ is equivalent to domination on
all half-open intervals $(t, s]$ with $t < s$. -/
theorem measure_le_iff_measure_Ioc_le {T : ℝ} (α₁ α₂ : PeriodicStieltjes T) :
    α₁.measure ≤ α₂.measure ↔
      ∀ t s : ℝ, t < s → α₁.measure (Ioc t s) ≤ α₂.measure (Ioc t s) :=
  (measure_le_iff_sub_le α₁ α₂).trans (measure_Ioc_le_iff_sub_le α₁ α₂).symm

/-- Borel measure domination $\mu_{\alpha_1} \le \mu_{\alpha_2}$ is equivalent to domination on
all half-open intervals $[t, s)$ with $t < s$. -/
theorem measure_le_iff_measure_Ico_le {T : ℝ} (α₁ α₂ : PeriodicStieltjes T) :
    α₁.measure ≤ α₂.measure ↔
      ∀ t s : ℝ, t < s → α₁.measure (Ico t s) ≤ α₂.measure (Ico t s) :=
  (measure_le_iff_sub_le α₁ α₂).trans (measure_Ico_le_iff_sub_le α₁ α₂).symm

theorem activeSupport_mono_of_sub_le {T : ℝ} {α₁ α₂ : PeriodicStieltjes T}
    (h : ∀ ⦃t s : ℝ⦄, t ≤ s → α₁ s - α₁ t ≤ α₂ s - α₂ t) :
    α₁.activeSupport ⊆ α₂.activeSupport := fun t ht ↦ by
  rw [mem_activeSupport_iff] at ht ⊢
  exact fun ε hε ↦ (ht ε hε).trans_le (h (by linarith : t - ε ≤ t + ε))

theorem hasDerivAt_le_of_sub_le {T : ℝ} {α₁ α₂ : PeriodicStieltjes T}
    (h : ∀ ⦃t s : ℝ⦄, t ≤ s → α₁ s - α₁ t ≤ α₂ s - α₂ t) {t d₁ d₂ : ℝ}
    (hd₁ : HasDerivAt α₁ d₁ t) (hd₂ : HasDerivAt α₂ d₂ t) : d₁ ≤ d₂ := by
  have hmono : Monotone (fun x : ℝ ↦ α₂ x - α₁ x) := fun _ _ huv ↦ by linarith [h huv]
  have hnn : 0 ≤ d₂ - d₁ := (hd₂.sub hd₁).deriv ▸ hmono.deriv_nonneg
  linarith

theorem deriv_le_of_sub_le {T : ℝ} {α₁ α₂ : PeriodicStieltjes T}
    (h : ∀ ⦃t s : ℝ⦄, t ≤ s → α₁ s - α₁ t ≤ α₂ s - α₂ t) {t : ℝ}
    (hd₁ : DifferentiableAt ℝ α₁ t) (hd₂ : DifferentiableAt ℝ α₂ t) :
    deriv α₁ t ≤ deriv α₂ t :=
  hasDerivAt_le_of_sub_le h hd₁.hasDerivAt hd₂.hasDerivAt

theorem ae_deriv_le_of_sub_le {T : ℝ} {α₁ α₂ : PeriodicStieltjes T}
    (h : ∀ ⦃t s : ℝ⦄, t ≤ s → α₁ s - α₁ t ≤ α₂ s - α₂ t) :
    ∀ᵐ t : ℝ, deriv α₁ t ≤ deriv α₂ t := by
  filter_upwards [α₁.mono.ae_differentiableAt, α₂.mono.ae_differentiableAt] with t hd₁ hd₂
  exact deriv_le_of_sub_le h hd₁ hd₂

theorem effortFromDensity_ae_le_of_sub_le {T : ℝ} (hT : 0 < T) {η₁ η₂ : ℝ → ℝ}
    (hper₁ : Periodic η₁ T) (hnn₁ : ∀ᵐ t, 0 ≤ η₁ t) (hint₁ : IntervalIntegrable η₁ volume 0 T)
    (hper₂ : Periodic η₂ T) (hnn₂ : ∀ᵐ t, 0 ≤ η₂ t) (hint₂ : IntervalIntegrable η₂ volume 0 T)
    (h : ∀ ⦃t s : ℝ⦄, t ≤ s →
      effortFromDensity hT η₁ hper₁ hnn₁ hint₁ s -
          effortFromDensity hT η₁ hper₁ hnn₁ hint₁ t ≤
        effortFromDensity hT η₂ hper₂ hnn₂ hint₂ s -
          effortFromDensity hT η₂ hper₂ hnn₂ hint₂ t) :
    η₁ ≤ᵐ[volume] η₂ := by
  have hloc₁ : LocallyIntegrable η₁ volume := fun x ↦
    ⟨Ioc (x - 1) (x + 1), Ioc_mem_nhds (by linarith) (by linarith),
      (hper₁.intervalIntegrable₀ hT.ne' hint₁ (x - 1) (x + 1)).1⟩
  have hloc₂ : LocallyIntegrable η₂ volume := fun x ↦
    ⟨Ioc (x - 1) (x + 1), Ioc_mem_nhds (by linarith) (by linarith),
      (hper₂.intervalIntegrable₀ hT.ne' hint₂ (x - 1) (x + 1)).1⟩
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc₁,
    LocallyIntegrable.ae_hasDerivAt_integral hloc₂] with t hd₁ hd₂
  exact hasDerivAt_le_of_sub_le h
    ((hd₁ 0).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp))
    ((hd₂ 0).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp))

theorem jump_le_of_sub_le {T : ℝ} {α₁ α₂ : PeriodicStieltjes T}
    (h : ∀ ⦃t s : ℝ⦄, t ≤ s → α₁ s - α₁ t ≤ α₂ s - α₂ t) (t : ℝ) :
    α₁ t - leftLim α₁ t ≤ α₂ t - leftLim α₂ t :=
  le_of_tendsto_of_tendsto (tendsto_const_nhds.sub (α₁.mono.tendsto_leftLim t))
    (tendsto_const_nhds.sub (α₂.mono.tendsto_leftLim t))
    (eventually_nhdsWithin_of_forall fun _ hs ↦ h (mem_Iio.mp hs).le)

theorem rightLim_sub_leftLim_le_of_sub_le {T : ℝ} {α₁ α₂ : PeriodicStieltjes T}
    (h : ∀ ⦃t s : ℝ⦄, t ≤ s → α₁ s - α₁ t ≤ α₂ s - α₂ t) (t : ℝ) :
    rightLim α₁ t - leftLim α₁ t ≤ rightLim α₂ t - leftLim α₂ t := by
  rw [α₁.rightLim_eq, α₂.rightLim_eq]; exact jump_le_of_sub_le h t

theorem not_continuousAt_of_sub_le {T : ℝ} {α₁ α₂ : PeriodicStieltjes T}
    (h : ∀ ⦃t s : ℝ⦄, t ≤ s → α₁ s - α₁ t ≤ α₂ s - α₂ t) {t : ℝ}
    (hnc : ¬ ContinuousAt α₁ t) : ¬ ContinuousAt α₂ t := fun hc₂ ↦ by
  have heq₂ : leftLim α₂ t = α₂ t := by
    have hlr := α₂.mono.continuousAt_iff_leftLim_eq_rightLim.mp hc₂
    rwa [α₂.rightLim_eq] at hlr
  have hjump_ge : 0 ≤ α₁ t - leftLim α₁ t := sub_nonneg.mpr (α₁.mono.leftLim_le le_rfl)
  have heq₁ : leftLim α₁ t = rightLim α₁ t := by
    rw [α₁.rightLim_eq]; linarith [jump_le_of_sub_le h t, heq₂]
  exact hnc (α₁.mono.continuousAt_iff_leftLim_eq_rightLim.mpr heq₁)

end PeriodicStieltjes

/-! ### Open effort-monotonicity conjecture -/

/-- Open effort-monotonicity conjecture for given periodic problem data $(T, \delta, c, w)$:
whenever $0 < \bar\eta_1 < \bar\eta_2$, cumulative increments of the optimal effort profile for
$\bar\eta_1$ are dominated on every interval by those for $\bar\eta_2$. -/
def MonotoneEffortConjecture (T δ : ℝ) (c w : ℝ → ℝ)
    (h : IsExistenceData T c w) (hδ : 0 < δ) : Prop :=
  ∀ ⦃η₁ η₂ : ℝ⦄ (hη₁ : 0 < η₁) (hη₂ : 0 < η₂), η₁ < η₂ →
    ∀ ⦃t s : ℝ⦄, t ≤ s →
      optControl T δ η₁ c w h hδ hη₁ s - optControl T δ η₁ c w h hδ hη₁ t ≤
        optControl T δ η₂ c w h hδ hη₂ s - optControl T δ η₂ c w h hδ hη₂ t

theorem monotoneEffortConjecture_def (T δ : ℝ) (c w : ℝ → ℝ)
    (h : IsExistenceData T c w) (hδ : 0 < δ) :
    MonotoneEffortConjecture T δ c w h hδ =
      (∀ ⦃η₁ η₂ : ℝ⦄ (hη₁ : 0 < η₁) (hη₂ : 0 < η₂), η₁ < η₂ →
        ∀ ⦃t s : ℝ⦄, t ≤ s →
          optControl T δ η₁ c w h hδ hη₁ s - optControl T δ η₁ c w h hδ hη₁ t ≤
            optControl T δ η₂ c w h hδ hη₂ s - optControl T δ η₂ c w h hδ hη₂ t) := by rfl

@[simp]
theorem monotoneEffortConjecture_iff (T δ : ℝ) (c w : ℝ → ℝ)
    (h : IsExistenceData T c w) (hδ : 0 < δ) :
    MonotoneEffortConjecture T δ c w h hδ ↔
      ∀ ⦃η₁ η₂ : ℝ⦄ (hη₁ : 0 < η₁) (hη₂ : 0 < η₂), η₁ < η₂ →
        ∀ ⦃t s : ℝ⦄, t ≤ s →
          optControl T δ η₁ c w h hδ hη₁ s - optControl T δ η₁ c w h hδ hη₁ t ≤
            optControl T δ η₂ c w h hδ hη₂ s - optControl T δ η₂ c w h hδ hη₂ t := Iff.rfl

/-- Equivalence between `MonotoneEffortConjecture` and Borel measure domination
$\mu_{\alpha_{\mathrm{opt},\bar\eta_1}} \le \mu_{\alpha_{\mathrm{opt},\bar\eta_2}}$ for all
$0 < \bar\eta_1 < \bar\eta_2$. -/
theorem monotoneEffortConjecture_iff_measure_le (T δ : ℝ) (c w : ℝ → ℝ)
    (h : IsExistenceData T c w) (hδ : 0 < δ) :
    MonotoneEffortConjecture T δ c w h hδ ↔
      ∀ ⦃η₁ η₂ : ℝ⦄ (hη₁ : 0 < η₁) (hη₂ : 0 < η₂), η₁ < η₂ →
        (optControl T δ η₁ c w h hδ hη₁).measure ≤
          (optControl T δ η₂ c w h hδ hη₂).measure := by
  rw [monotoneEffortConjecture_iff]
  exact ⟨fun hc _ _ h₁ h₂ hlt ↦ (PeriodicStieltjes.measure_le_iff_sub_le _ _).mpr (hc h₁ h₂ hlt),
    fun hm _ _ h₁ h₂ hlt _ _ hts ↦
      (PeriodicStieltjes.measure_le_iff_sub_le _ _).mp (hm h₁ h₂ hlt) _ _ hts⟩

/-- Equivalence between `MonotoneEffortConjecture` and domination of optimal effort measures on
all half-open intervals $[t, s)$ with $t < s$. -/
theorem monotoneEffortConjecture_iff_measure_Ico_le (T δ : ℝ) (c w : ℝ → ℝ)
    (h : IsExistenceData T c w) (hδ : 0 < δ) :
    MonotoneEffortConjecture T δ c w h hδ ↔
      ∀ ⦃η₁ η₂ : ℝ⦄ (hη₁ : 0 < η₁) (hη₂ : 0 < η₂), η₁ < η₂ →
        ∀ ⦃t s : ℝ⦄, t < s →
          (optControl T δ η₁ c w h hδ hη₁).measure (Ico t s) ≤
            (optControl T δ η₂ c w h hδ hη₂).measure (Ico t s) := by
  rw [monotoneEffortConjecture_iff_measure_le]
  exact ⟨fun hm _ _ h₁ h₂ hlt _ _ hts ↦
      (PeriodicStieltjes.measure_le_iff_measure_Ico_le _ _).mp (hm h₁ h₂ hlt) _ _ hts,
    fun hI _ _ h₁ h₂ hlt ↦
      (PeriodicStieltjes.measure_le_iff_measure_Ico_le _ _).mpr (hI h₁ h₂ hlt)⟩

/-- Equivalence between `MonotoneEffortConjecture` and domination of optimal effort measures on
all half-open intervals $(t, s]$ with $t < s$. -/
theorem monotoneEffortConjecture_iff_measure_Ioc_le (T δ : ℝ) (c w : ℝ → ℝ)
    (h : IsExistenceData T c w) (hδ : 0 < δ) :
    MonotoneEffortConjecture T δ c w h hδ ↔
      ∀ ⦃η₁ η₂ : ℝ⦄ (hη₁ : 0 < η₁) (hη₂ : 0 < η₂), η₁ < η₂ →
        ∀ ⦃t s : ℝ⦄, t < s →
          (optControl T δ η₁ c w h hδ hη₁).measure (Ioc t s) ≤
            (optControl T δ η₂ c w h hδ hη₂).measure (Ioc t s) := by
  rw [monotoneEffortConjecture_iff_measure_le]
  exact ⟨fun hm _ _ h₁ h₂ hlt _ _ hts ↦
      (PeriodicStieltjes.measure_le_iff_measure_Ioc_le _ _).mp (hm h₁ h₂ hlt) _ _ hts,
    fun hI _ _ h₁ h₂ hlt ↦
      (PeriodicStieltjes.measure_le_iff_measure_Ioc_le _ _).mpr (hI h₁ h₂ hlt)⟩

/-- Universal form of the open effort-monotonicity conjecture across all admissible periodic
problem data. -/
def UniversalMonotoneEffortConjecture : Prop :=
  ∀ (T δ : ℝ) (c w : ℝ → ℝ) (h : IsExistenceData T c w) (hδ : 0 < δ),
    MonotoneEffortConjecture T δ c w h hδ

theorem universalMonotoneEffortConjecture_def :
    UniversalMonotoneEffortConjecture =
      (∀ (T δ : ℝ) (c w : ℝ → ℝ) (h : IsExistenceData T c w) (hδ : 0 < δ),
        MonotoneEffortConjecture T δ c w h hδ) := by rfl

@[simp]
theorem universalMonotoneEffortConjecture_iff :
    UniversalMonotoneEffortConjecture ↔
      ∀ (T δ : ℝ) (c w : ℝ → ℝ) (h : IsExistenceData T c w) (hδ : 0 < δ),
        MonotoneEffortConjecture T δ c w h hδ := Iff.rfl

/-! ### Unconditional consequences of `MonotoneEffortConjecture` -/

/-- Under `MonotoneEffortConjecture`, $0 < \bar\eta_1 < \bar\eta_2$ implies strict Borel measure
domination $\mu_{\alpha_{\mathrm{opt},\bar\eta_1}} < \mu_{\alpha_{\mathrm{opt},\bar\eta_2}}$. -/
theorem measure_lt_of_conjecture {T δ : ℝ} {c w : ℝ → ℝ}
    {h : IsExistenceData T c w} {hδ : 0 < δ} (hconj : MonotoneEffortConjecture T δ c w h hδ)
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη : η₁ < η₂) :
    (optControl T δ η₁ c w h hδ hη₁).measure < (optControl T δ η₂ c w h hδ hη₂).measure := by
  rw [Measure.lt_iff]
  refine ⟨(monotoneEffortConjecture_iff_measure_le T δ c w h hδ).mp hconj hη₁ hη₂ hη,
    Ioc 0 T, measurableSet_Ioc, ?_⟩
  rw [PeriodicStieltjes.measure_Ioc_zero_period, PeriodicStieltjes.measure_Ioc_zero_period,
    optControl_apply_period, optControl_apply_period]
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos h.period_pos hη₂)).mpr
    (mul_lt_mul_of_pos_left hη h.period_pos)

/-- Under `MonotoneEffortConjecture`, the active support $\Omega(\alpha_{\mathrm{opt},\bar\eta})$
is monotone nondecreasing with respect to $\bar\eta$. -/
theorem activeSupport_mono_of_conjecture {T δ : ℝ} {c w : ℝ → ℝ}
    {h : IsExistenceData T c w} {hδ : 0 < δ} (hconj : MonotoneEffortConjecture T δ c w h hδ)
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη : η₁ < η₂) :
    (optControl T δ η₁ c w h hδ hη₁).activeSupport ⊆
      (optControl T δ η₂ c w h hδ hη₂).activeSupport :=
  PeriodicStieltjes.activeSupport_mono_of_sub_le
    ((monotoneEffortConjecture_iff T δ c w h hδ).mp hconj hη₁ hη₂ hη)

/-- Under `MonotoneEffortConjecture`, at any time $t$ where both optimal cumulative effort
profiles have derivatives $d_1, d_2$, one has $d_1 \le d_2$. -/
theorem hasDerivAt_mono_of_conjecture {T δ : ℝ} {c w : ℝ → ℝ}
    {h : IsExistenceData T c w} {hδ : 0 < δ} (hconj : MonotoneEffortConjecture T δ c w h hδ)
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη : η₁ < η₂) {t d₁ d₂ : ℝ}
    (hd₁ : HasDerivAt (optControl T δ η₁ c w h hδ hη₁) d₁ t)
    (hd₂ : HasDerivAt (optControl T δ η₂ c w h hδ hη₂) d₂ t) : d₁ ≤ d₂ :=
  PeriodicStieltjes.hasDerivAt_le_of_sub_le
    ((monotoneEffortConjecture_iff T δ c w h hδ).mp hconj hη₁ hη₂ hη) hd₁ hd₂

/-- Under `MonotoneEffortConjecture`, at every time $t$ where both optimal cumulative effort
profiles are differentiable, their derivatives satisfy
$\alpha'_{\mathrm{opt},\bar\eta_1}(t) \le \alpha'_{\mathrm{opt},\bar\eta_2}(t)$. -/
theorem deriv_mono_of_conjecture {T δ : ℝ} {c w : ℝ → ℝ}
    {h : IsExistenceData T c w} {hδ : 0 < δ} (hconj : MonotoneEffortConjecture T δ c w h hδ)
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη : η₁ < η₂) {t : ℝ}
    (hd₁ : DifferentiableAt ℝ (optControl T δ η₁ c w h hδ hη₁) t)
    (hd₂ : DifferentiableAt ℝ (optControl T δ η₂ c w h hδ hη₂) t) :
    deriv (optControl T δ η₁ c w h hδ hη₁) t ≤ deriv (optControl T δ η₂ c w h hδ hη₂) t :=
  PeriodicStieltjes.deriv_le_of_sub_le
    ((monotoneEffortConjecture_iff T δ c w h hδ).mp hconj hη₁ hη₂ hη) hd₁ hd₂

/-- Under `MonotoneEffortConjecture`, the derivatives of the optimal cumulative effort profiles
satisfy $\alpha'_{\mathrm{opt},\bar\eta_1}(t) \le \alpha'_{\mathrm{opt},\bar\eta_2}(t)$ almost
everywhere on $\mathbb{R}$. -/
theorem ae_deriv_mono_of_conjecture {T δ : ℝ} {c w : ℝ → ℝ}
    {h : IsExistenceData T c w} {hδ : 0 < δ} (hconj : MonotoneEffortConjecture T δ c w h hδ)
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη : η₁ < η₂) :
    ∀ᵐ t : ℝ,
      deriv (optControl T δ η₁ c w h hδ hη₁) t ≤ deriv (optControl T δ η₂ c w h hδ hη₂) t :=
  PeriodicStieltjes.ae_deriv_le_of_sub_le
    ((monotoneEffortConjecture_iff T δ c w h hδ).mp hconj hη₁ hη₂ hη)

/-- Under `MonotoneEffortConjecture`, whenever the optimal cumulative effort profiles at levels
$\bar\eta_1 < \bar\eta_2$ are generated by periodic $L^1_+$ densities $u_1, u_2$, those densities
satisfy $u_1 \le u_2$ almost everywhere. -/
theorem density_ae_mono_of_conjecture {T δ : ℝ} {c w : ℝ → ℝ}
    {h : IsExistenceData T c w} {hδ : 0 < δ} (hconj : MonotoneEffortConjecture T δ c w h hδ)
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη : η₁ < η₂)
    {u₁ u₂ : ℝ → ℝ} (hper₁ : Periodic u₁ T) (hnn₁ : ∀ᵐ t, 0 ≤ u₁ t)
    (hint₁ : IntervalIntegrable u₁ volume 0 T) (hper₂ : Periodic u₂ T) (hnn₂ : ∀ᵐ t, 0 ≤ u₂ t)
    (hint₂ : IntervalIntegrable u₂ volume 0 T)
    (heq₁ : optControl T δ η₁ c w h hδ hη₁ =
      PeriodicStieltjes.effortFromDensity h.period_pos u₁ hper₁ hnn₁ hint₁)
    (heq₂ : optControl T δ η₂ c w h hδ hη₂ =
      PeriodicStieltjes.effortFromDensity h.period_pos u₂ hper₂ hnn₂ hint₂) :
    u₁ ≤ᵐ[volume] u₂ :=
  PeriodicStieltjes.effortFromDensity_ae_le_of_sub_le h.period_pos hper₁ hnn₁ hint₁
    hper₂ hnn₂ hint₂ fun _ _ hts ↦ by
      have hle := (monotoneEffortConjecture_iff T δ c w h hδ).mp hconj hη₁ hη₂ hη hts
      rwa [heq₁, heq₂] at hle

/-- Under `MonotoneEffortConjecture`, atomic jump masses
$\alpha_{\mathrm{opt},\bar\eta}(t) - \alpha_{\mathrm{opt},\bar\eta}(t-)$ are monotone
nondecreasing with respect to $\bar\eta$ at every time $t \in \mathbb{R}$. -/
theorem jump_mono_of_conjecture {T δ : ℝ} {c w : ℝ → ℝ}
    {h : IsExistenceData T c w} {hδ : 0 < δ} (hconj : MonotoneEffortConjecture T δ c w h hδ)
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη : η₁ < η₂) (t : ℝ) :
    optControl T δ η₁ c w h hδ hη₁ t - leftLim (optControl T δ η₁ c w h hδ hη₁) t ≤
      optControl T δ η₂ c w h hδ hη₂ t - leftLim (optControl T δ η₂ c w h hδ hη₂) t :=
  PeriodicStieltjes.jump_le_of_sub_le
    ((monotoneEffortConjecture_iff T δ c w h hδ).mp hconj hη₁ hη₂ hη) t

/-- Under `MonotoneEffortConjecture`, the two-sided jump sizes
$\alpha_{\mathrm{opt},\bar\eta}(t+) - \alpha_{\mathrm{opt},\bar\eta}(t-)$ are monotone
nondecreasing with respect to $\bar\eta$ at every time $t \in \mathbb{R}$. -/
theorem rightLim_sub_leftLim_mono_of_conjecture {T δ : ℝ} {c w : ℝ → ℝ}
    {h : IsExistenceData T c w} {hδ : 0 < δ} (hconj : MonotoneEffortConjecture T δ c w h hδ)
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη : η₁ < η₂) (t : ℝ) :
    rightLim (optControl T δ η₁ c w h hδ hη₁) t - leftLim (optControl T δ η₁ c w h hδ hη₁) t ≤
      rightLim (optControl T δ η₂ c w h hδ hη₂) t -
        leftLim (optControl T δ η₂ c w h hδ hη₂) t :=
  PeriodicStieltjes.rightLim_sub_leftLim_le_of_sub_le
    ((monotoneEffortConjecture_iff T δ c w h hδ).mp hconj hη₁ hη₂ hη) t

/-- Under `MonotoneEffortConjecture`, singleton atomic masses
$\mu_{\alpha_{\mathrm{opt},\bar\eta}}(\{t\})$ are monotone nondecreasing with respect to
$\bar\eta$. -/
theorem measure_singleton_mono_of_conjecture {T δ : ℝ} {c w : ℝ → ℝ}
    {h : IsExistenceData T c w} {hδ : 0 < δ} (hconj : MonotoneEffortConjecture T δ c w h hδ)
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη : η₁ < η₂) (t : ℝ) :
    (optControl T δ η₁ c w h hδ hη₁).measure {t} ≤
      (optControl T δ η₂ c w h hδ hη₂).measure {t} :=
  Measure.measure_mono_left
    ((monotoneEffortConjecture_iff_measure_le T δ c w h hδ).mp hconj hη₁ hη₂ hη) {t}

/-- Under `MonotoneEffortConjecture`, if $\alpha_{\mathrm{opt},\bar\eta_1}$ has a jump
discontinuity at $t$ and $\bar\eta_1 < \bar\eta_2$, then $\alpha_{\mathrm{opt},\bar\eta_2}$ also
has a jump discontinuity at $t$. -/
theorem not_continuousAt_of_conjecture {T δ : ℝ} {c w : ℝ → ℝ}
    {h : IsExistenceData T c w} {hδ : 0 < δ} (hconj : MonotoneEffortConjecture T δ c w h hδ)
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη : η₁ < η₂) {t : ℝ}
    (hnc : ¬ ContinuousAt (optControl T δ η₁ c w h hδ hη₁) t) :
    ¬ ContinuousAt (optControl T δ η₂ c w h hδ hη₂) t :=
  PeriodicStieltjes.not_continuousAt_of_sub_le
    ((monotoneEffortConjecture_iff T δ c w h hδ).mp hconj hη₁ hη₂ hη) hnc

/-! ### Autonomous constant-environment verification -/

/-- Positive constant inflow and weight functions satisfy `IsExistenceData` for any period
$T > 0$. -/
theorem isExistenceData_const {T c₀ w₀ : ℝ} (hT : 0 < T) (hc : 0 < c₀) (hw : 0 < w₀) :
    IsExistenceData T (fun _ ↦ c₀) (fun _ ↦ w₀) :=
  (isExistenceData_iff T (fun _ ↦ c₀) (fun _ ↦ w₀)).mpr
    ⟨hT, fun _ ↦ rfl, fun _ ↦ rfl, intervalIntegrable_const, intervalIntegrable_const,
      Eventually.of_forall fun _ ↦ hc.le, Eventually.of_forall fun _ ↦ hw.le,
      fun h0 ↦ hc.ne' h0.exists.choose_spec, fun h0 ↦ hw.ne' h0.exists.choose_spec,
      Or.inl (Eventually.of_forall fun _ ↦ hc)⟩

/-- In an autonomous environment with constant inflow $c_0$ and weight $w_0$, translation
invariance and uniqueness force the optimal cumulative effort profile to be the uniform linear
profile $\alpha_{\mathrm{opt},\bar\eta}(t) = \bar\eta t$. -/
theorem optControl_const_apply {T δ ηBar c₀ w₀ : ℝ}
    (h : IsExistenceData T (fun _ ↦ c₀) (fun _ ↦ w₀)) (hδ : 0 < δ) (hη : 0 < ηBar) (t : ℝ) :
    optControl T δ ηBar (fun _ ↦ c₀) (fun _ ↦ w₀) h hδ hη t = ηBar * t := by
  let α := optControl T δ ηBar (fun _ ↦ c₀) (fun _ ↦ w₀) h hδ hη
  have hT : 0 < T := h.period_pos
  have hadd : ∀ x y : ℝ, α (x + y) = α x + α y := fun x y ↦ by
    have hopt := (isOptimal_shift_iff hT h.c_periodic h.w_periodic h.c_integrable α y).mpr
      (optControl_isOptimal h hδ hη)
    have hx := congr_arg (fun γ : PeriodicStieltjes T ↦ γ x) (optControl_unique h hδ hη hopt)
    simp only [PeriodicStieltjes.shift_apply] at hx; linarith
  have hnat : ∀ (n : ℕ) (u : ℝ), α (n * u) = n * α u := fun n u ↦ by
    induction n with
    | zero => simp [α]
    | succ n ih =>
      push_cast; rw [show ((n : ℝ) + 1) * u = (n : ℝ) * u + u by ring, hadd, ih]; ring
  have hneg : ∀ u : ℝ, α (-u) = -α u := fun u ↦ by
    have h0 := hadd (-u) u; rw [neg_add_cancel, α.apply_zero] at h0; linarith
  have hint : ∀ (k : ℤ) (u : ℝ), α (k * u) = k * α u := fun k u ↦ by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using hnat n u
    · push_cast; rw [show -(n : ℝ) * u = -((n : ℝ) * u) by ring, hneg, hnat]; ring
  have hrat : ∀ q : ℚ, α (q * T) = ηBar * (q * T) := fun q ↦ by
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hqT : (q.den : ℝ) * ((q : ℝ) * T) = (q.num : ℝ) * T := by
      rw [Rat.cast_def]; field_simp [hden_ne]
    refine mul_left_cancel₀ hden_ne ?_
    calc (q.den : ℝ) * α (q * T) = α ((q.den : ℝ) * (q * T)) := (hnat q.den (q * T)).symm
      _ = α ((q.num : ℝ) * T) := by rw [hqT]
      _ = (q.num : ℝ) * (T * ηBar) := by rw [hint q.num T, optControl_apply_period h hδ hη]
      _ = ηBar * ((q.num : ℝ) * T) := by ring
      _ = ηBar * ((q.den : ℝ) * ((q : ℝ) * T)) := by rw [hqT]
      _ = (q.den : ℝ) * (ηBar * (q * T)) := by ring
  by_contra hne
  have hε : 0 < |α t - ηBar * t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let δq : ℝ := |α t - ηBar * t| / (2 * (ηBar * T))
  have hδq : 0 < δq := div_pos hε (by positivity)
  obtain ⟨q₁, hq₁_low, hq₁_high⟩ := exists_rat_btwn (sub_lt_self (t / T) hδq)
  obtain ⟨q₂, hq₂_low, hq₂_high⟩ := exists_rat_btwn (lt_add_of_pos_right (t / T) hδq)
  have hα_ge : ηBar * ((q₁ : ℝ) * T) ≤ α t :=
    (hrat q₁).symm.trans_le (α.mono ((le_div_iff₀ hT).mp hq₁_high.le))
  have hα_le : α t ≤ ηBar * ((q₂ : ℝ) * T) :=
    (α.mono ((div_le_iff₀ hT).mp hq₂_low.le)).trans_eq (hrat q₂)
  have hlow_mul : t - δq * T < (q₁ : ℝ) * T := by
    have hm := mul_lt_mul_of_pos_right hq₁_low hT
    rwa [sub_mul, div_mul_cancel₀ _ hT.ne'] at hm
  have hhigh_mul : (q₂ : ℝ) * T < t + δq * T := by
    have hm := mul_lt_mul_of_pos_right hq₂_high hT
    rwa [add_mul, div_mul_cancel₀ _ hT.ne'] at hm
  have hδT : ηBar * (δq * T) = |α t - ηBar * t| / 2 := by
    dsimp only [δq]; field_simp [hη.ne', hT.ne']
  have habs_lt : |α t - ηBar * t| < |α t - ηBar * t| / 2 := abs_lt.mpr
    ⟨by nlinarith [mul_lt_mul_of_pos_left hlow_mul hη],
      by nlinarith [mul_lt_mul_of_pos_left hhigh_mul hη]⟩
  linarith

/-- In the autonomous constant-environment regime, `MonotoneEffortConjecture` holds
unconditionally. -/
theorem monotoneEffortConjecture_const {T δ c₀ w₀ : ℝ}
    (h : IsExistenceData T (fun _ ↦ c₀) (fun _ ↦ w₀)) (hδ : 0 < δ) :
    MonotoneEffortConjecture T δ (fun _ ↦ c₀) (fun _ ↦ w₀) h hδ := by
  rw [monotoneEffortConjecture_iff]
  intro η₁ η₂ hη₁ hη₂ hlt t s hts
  rw [optControl_const_apply h hδ hη₁ s, optControl_const_apply h hδ hη₁ t,
    optControl_const_apply h hδ hη₂ s, optControl_const_apply h hδ hη₂ t]
  nlinarith

/-! ### Counterexamples to strict-inequality reformulation in `\label{conj:1}` -/

/-- Whenever $\mu_{\alpha_1} \le \mu_{\alpha_2}$ and $\Omega(\alpha_2) \ne \mathbb{R}$, there
exists a nontrivial interval $(t, s)$ on which both $\alpha_1$ and $\alpha_2$ are constant,
refuting equivalence with the strict inequality $\alpha_1(s) - \alpha_1(t) <
\alpha_2(s) - \alpha_2(t)$ in `\label{conj:1}`. -/
theorem not_strict_sub_lt_of_activeSupport_ne_univ {T : ℝ} {α₁ α₂ : PeriodicStieltjes T}
    (hle : α₁.measure ≤ α₂.measure) (hne : α₂.activeSupport ≠ univ) :
    ∃ t s : ℝ, t < s ∧ α₁ s - α₁ t = 0 ∧ α₂ s - α₂ t = 0 ∧
      ¬ (α₁ s - α₁ t < α₂ s - α₂ t) := by
  have hex : ∃ t₀ : ℝ, t₀ ∉ α₂.activeSupport := by
    by_contra hall; push Not at hall; exact hne (eq_univ_iff_forall.mpr hall)
  obtain ⟨t₀, ht₀⟩ := hex
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.mp (α₂.eventually_eq_const_of_notMem_activeSupport ht₀)
  have h1 : α₂ (t₀ - ε / 2) = α₂ t₀ := hball (by
    rw [Real.dist_eq, show t₀ - ε / 2 - t₀ = -(ε / 2) by ring, abs_neg,
      abs_of_pos (half_pos hε)]; linarith)
  have h2 : α₂ (t₀ + ε / 2) = α₂ t₀ := hball (by
    rw [Real.dist_eq, show t₀ + ε / 2 - t₀ = ε / 2 by ring,
      abs_of_pos (half_pos hε)]; linarith)
  have hα₂ : α₂ (t₀ + ε / 2) - α₂ (t₀ - ε / 2) = 0 := by linarith
  have hle_sub := (PeriodicStieltjes.measure_le_iff_sub_le α₁ α₂).mp hle
    (t₀ - ε / 2) (t₀ + ε / 2) (by linarith)
  have hnn_sub : 0 ≤ α₁ (t₀ + ε / 2) - α₁ (t₀ - ε / 2) :=
    sub_nonneg.mpr (α₁.mono (by linarith))
  have hα₁ : α₁ (t₀ + ε / 2) - α₁ (t₀ - ε / 2) = 0 := by linarith
  exact ⟨t₀ - ε / 2, t₀ + ε / 2, by linarith, hα₁, hα₂,
    by rw [hα₁, hα₂]; exact lt_irrefl 0⟩

private lemma atomAt_sub_le_of_le {T : ℝ} (hT : 0 < T) (tStar : ℝ) (ht : tStar ∈ Ioc 0 T)
    {m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hle : m₁ ≤ m₂) {t s : ℝ} (hts : t ≤ s) :
    PeriodicStieltjes.atomAt hT tStar ht m₁ hm₁ s -
        PeriodicStieltjes.atomAt hT tStar ht m₁ hm₁ t ≤
      PeriodicStieltjes.atomAt hT tStar ht m₂ hm₂ s -
        PeriodicStieltjes.atomAt hT tStar ht m₂ hm₂ t := by
  simp only [PeriodicStieltjes.atomAt_apply]
  have hfl : (⌊(t - tStar) / T⌋ : ℝ) ≤ (⌊(s - tStar) / T⌋ : ℝ) := by
    exact_mod_cast Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hts tStar) hT.le)
  simp_rw [show ∀ m a b c : ℝ, m * (a - c) - m * (b - c) = m * (a - b) by
    intro m a b c; ring]
  exact mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hfl)

/-- Unconditional counterexample to the strict-$<$ reformulation in `\label{conj:1}`
(`PeriodicControl_preprint.tex`, lines 2098–2099): on `(1, sawtoothDownInflow, 1)`, for every
$\delta > 0$ there exists $\eta_0 > 0$ such that for all $0 < \bar\eta_1 < \bar\eta_2 < \eta_0$,
non-strict domination $\mu_1([t, s)) \le \mu_2([t, s))$ holds unconditionally, yet both
cumulative increments vanish on $[\tfrac{1}{8}, \tfrac{1}{4}]$, refuting equivalence with strict
increment inequality $\alpha_1(s) - \alpha_1(t) < \alpha_2(s) - \alpha_2(t)$. -/
theorem counterexample_conjecture_strict_lt {δ : ℝ} (hδ : 0 < δ) :
    IsPiecewiseRegularData 1 sawtoothDownInflow (fun _ ↦ 1) ∧
    IsExistenceData 1 sawtoothDownInflow (fun _ ↦ 1) ∧
    ∃ η₀ > 0, ∀ ⦃η₁ η₂ : ℝ⦄ (hη₁ : 0 < η₁) (hη₂ : 0 < η₂), η₁ < η₂ → η₂ < η₀ →
      let α₁ := optControl 1 δ η₁ sawtoothDownInflow (fun _ ↦ 1)
        sawtoothDownInflow_isExistenceData hδ hη₁
      let α₂ := optControl 1 δ η₂ sawtoothDownInflow (fun _ ↦ 1)
        sawtoothDownInflow_isExistenceData hδ hη₂
      α₁.measure ≤ α₂.measure ∧
      (∀ ⦃t s : ℝ⦄, t < s → α₁.measure (Ico t s) ≤ α₂.measure (Ico t s)) ∧
      (∀ ⦃t s : ℝ⦄, t ≤ s → α₁ s - α₁ t ≤ α₂ s - α₂ t) ∧
      α₁ (1 / 4) - α₁ (1 / 8) = 0 ∧ α₂ (1 / 4) - α₂ (1 / 8) = 0 ∧
      ¬ (α₁ (1 / 4) - α₁ (1 / 8) < α₂ (1 / 4) - α₂ (1 / 8)) ∧
      ¬ ((∀ t s : ℝ, t < s → α₁.measure (Ico t s) ≤ α₂.measure (Ico t s)) ↔
          ∀ t s : ℝ, t < s → α₁ s - α₁ t < α₂ s - α₂ t) := by
  refine ⟨sawtoothDownInflow_isPiecewiseRegularData, sawtoothDownInflow_isExistenceData, ?_⟩
  obtain ⟨η₀, hη₀, hsmall⟩ := sawtoothDownInflow_pure_atom_for_small_etaBar hδ
  refine ⟨η₀, hη₀, fun η₁ η₂ hη₁ hη₂ hlt hη₂_lt ↦ ?_⟩
  obtain ⟨heq₁, hIcc₁, _⟩ := hsmall η₁ hη₁ (hlt.trans hη₂_lt)
  obtain ⟨heq₂, hIcc₂, _⟩ := hsmall η₂ hη₂ hη₂_lt
  have hsub : ∀ ⦃t s : ℝ⦄, t ≤ s →
      optControl 1 δ η₁ sawtoothDownInflow (fun _ ↦ 1)
          sawtoothDownInflow_isExistenceData hδ hη₁ s -
        optControl 1 δ η₁ sawtoothDownInflow (fun _ ↦ 1)
          sawtoothDownInflow_isExistenceData hδ hη₁ t ≤
      optControl 1 δ η₂ sawtoothDownInflow (fun _ ↦ 1)
          sawtoothDownInflow_isExistenceData hδ hη₂ s -
        optControl 1 δ η₂ sawtoothDownInflow (fun _ ↦ 1)
          sawtoothDownInflow_isExistenceData hδ hη₂ t := fun t s hts ↦ by
    rw [heq₁, heq₂]
    exact atomAt_sub_le_of_le zero_lt_one (1 / 2) ⟨by norm_num, by norm_num⟩
      (mul_pos zero_lt_one hη₁).le (mul_pos zero_lt_one hη₂).le (by linarith) hts
  have hmeas : (optControl 1 δ η₁ sawtoothDownInflow (fun _ ↦ 1)
      sawtoothDownInflow_isExistenceData hδ hη₁).measure ≤
      (optControl 1 δ η₂ sawtoothDownInflow (fun _ ↦ 1)
      sawtoothDownInflow_isExistenceData hδ hη₂).measure :=
    (PeriodicStieltjes.measure_le_iff_sub_le _ _).mpr hsub
  have hIco : ∀ ⦃t s : ℝ⦄, t < s →
      (optControl 1 δ η₁ sawtoothDownInflow (fun _ ↦ 1)
        sawtoothDownInflow_isExistenceData hδ hη₁).measure (Ico t s) ≤
      (optControl 1 δ η₂ sawtoothDownInflow (fun _ ↦ 1)
        sawtoothDownInflow_isExistenceData hδ hη₂).measure (Ico t s) :=
    fun t s hts ↦ (PeriodicStieltjes.measure_le_iff_measure_Ico_le _ _).mp hmeas t s hts
  have h1_0 : optControl 1 δ η₁ sawtoothDownInflow (fun _ ↦ 1)
      sawtoothDownInflow_isExistenceData hδ hη₁ (1 / 4) -
      optControl 1 δ η₁ sawtoothDownInflow (fun _ ↦ 1)
      sawtoothDownInflow_isExistenceData hδ hη₁ (1 / 8) = 0 := by
    rw [hIcc₁ (1 / 4) ⟨by norm_num, by norm_num⟩, hIcc₁ (1 / 8) ⟨by norm_num, by norm_num⟩]
    norm_num
  have h2_0 : optControl 1 δ η₂ sawtoothDownInflow (fun _ ↦ 1)
      sawtoothDownInflow_isExistenceData hδ hη₂ (1 / 4) -
      optControl 1 δ η₂ sawtoothDownInflow (fun _ ↦ 1)
      sawtoothDownInflow_isExistenceData hδ hη₂ (1 / 8) = 0 := by
    rw [hIcc₂ (1 / 4) ⟨by norm_num, by norm_num⟩, hIcc₂ (1 / 8) ⟨by norm_num, by norm_num⟩]
    norm_num
  have hnot_lt : ¬ (optControl 1 δ η₁ sawtoothDownInflow (fun _ ↦ 1)
      sawtoothDownInflow_isExistenceData hδ hη₁ (1 / 4) -
      optControl 1 δ η₁ sawtoothDownInflow (fun _ ↦ 1)
      sawtoothDownInflow_isExistenceData hδ hη₁ (1 / 8) <
      optControl 1 δ η₂ sawtoothDownInflow (fun _ ↦ 1)
      sawtoothDownInflow_isExistenceData hδ hη₂ (1 / 4) -
      optControl 1 δ η₂ sawtoothDownInflow (fun _ ↦ 1)
      sawtoothDownInflow_isExistenceData hδ hη₂ (1 / 8)) := by
    rw [h1_0, h2_0]; exact lt_irrefl 0
  refine ⟨hmeas, hIco, hsub, h1_0, h2_0, hnot_lt, fun hiff ↦ ?_⟩
  exact hnot_lt (hiff.mp (fun t s hts ↦ hIco hts) (1 / 8) (1 / 4) (by norm_num))

/-- Smooth regular-data refutation of the strict-$<$ reformulation in `\label{conj:1}`
(`PeriodicControl_preprint.tex`, lines 2098–2099): assuming `MonotoneEffortConjecture` on the
smooth datum `(1, cosineInflow, cosineInflow)` with $\delta = 1$, non-strict domination holds for
$\bar\eta_1 = \tfrac{1}{2} < \bar\eta_2 = 1$, yet $\Omega(\alpha_2) \ne \mathbb{R}$ produces a
holiday interval $(t, s)$ on which both increments vanish. -/
theorem counterexample_conjecture_strict_lt_regular :
    ∃ (T δ : ℝ) (c w : ℝ → ℝ) (hr : IsRegularData T c w) (hδ : 0 < δ),
      MonotoneEffortConjecture T δ c w hr.toIsExistenceData hδ →
        let α₁ := optControl T δ (1 / 2) c w hr.toIsExistenceData hδ (by norm_num)
        let α₂ := optControl T δ 1 c w hr.toIsExistenceData hδ zero_lt_one
        α₁.measure ≤ α₂.measure ∧
        (∀ ⦃t s : ℝ⦄, t < s → α₁.measure (Ico t s) ≤ α₂.measure (Ico t s)) ∧
        ∃ t s : ℝ, t < s ∧ α₁ s - α₁ t = 0 ∧ α₂ s - α₂ t = 0 ∧
          ¬ (α₁ s - α₁ t < α₂ s - α₂ t) ∧
          ¬ ((∀ u v : ℝ, u < v → α₁.measure (Ico u v) ≤ α₂.measure (Ico u v)) ↔
              ∀ u v : ℝ, u < v → α₁ v - α₁ u < α₂ v - α₂ u) := by
  obtain ⟨T, δ, c, w, hr, hδ, _, _, hne, _⟩ := counterexample_const_costRatio_nonconst_optControl
  refine ⟨T, δ, c, w, hr, hδ, fun hconj ↦ ?_⟩
  have hmeas : (optControl T δ (1 / 2) c w hr.toIsExistenceData hδ (by norm_num)).measure ≤
      (optControl T δ 1 c w hr.toIsExistenceData hδ zero_lt_one).measure :=
    (monotoneEffortConjecture_iff_measure_le T δ c w hr.toIsExistenceData hδ).mp hconj
      (by norm_num) zero_lt_one (by norm_num)
  have hIco : ∀ ⦃t s : ℝ⦄, t < s →
      (optControl T δ (1 / 2) c w hr.toIsExistenceData hδ (by norm_num)).measure (Ico t s) ≤
      (optControl T δ 1 c w hr.toIsExistenceData hδ zero_lt_one).measure (Ico t s) :=
    fun t s hts ↦ (PeriodicStieltjes.measure_le_iff_measure_Ico_le _ _).mp hmeas t s hts
  obtain ⟨t, s, hts, h1_0, h2_0, hnot⟩ := not_strict_sub_lt_of_activeSupport_ne_univ hmeas hne
  exact ⟨hmeas, hIco, t, s, hts, h1_0, h2_0, hnot, fun hiff ↦
    hnot (hiff.mp (fun u v huv ↦ hIco huv) t s hts)⟩

end Papers.arxiv_2502_06267
